import VersoManual

/-!
# Visual components and stylesheet for the MOLE book

Small, script-free Verso extensions and CSS rules shared by the chapters of `MoleSpecBook`:
editorial callouts, scrollable table wrappers, game-hop chains, compact status badges, and six
static figures (the Endorsement flow, the Credential flow, the 12-octet `draftEnc` collision, the
Moderation flow, the three-layer composition diagram, and the request-binding flow).
All HTML and SVG are self-contained, with no inline scripts or external assets.
-/

open Lean Elab
open Verso ArgParse Doc Elab Genre.Manual Html
open Verso.Output

namespace MoleSpec.Book.Style

/-! ## Callout boxes -/

/-- Configuration for a `callout` directive. -/
structure CalloutConfig where
  /-- Visual tone: `"note"`, `"scope"`, `"caution"`, or `"pending"`. -/
  kind : String
  /-- Short heading shown at the top of the box. -/
  title : String

section
variable {m : Type → Type} [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m]
  [MonadError m]

instance : FromArgs CalloutConfig m where
  fromArgs := CalloutConfig.mk <$> .namedD' `kind "note" <*> .namedD' `title "Note"

end

block_extension Block.callout (kind : String) (title : String) where
  data := ToJson.toJson (kind, title)
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => content.mapM goB
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ data content => do
      let .ok (kind, title) := FromJson.fromJson? (α := String × String) data
        | reportError s!"Invalid callout metadata: {data.compress}"; return .empty
      let cls := s!"mole-callout mole-callout-{kind}"
      pure html%{
        <aside class={cls}>
          <div class="mole-callout-title">{title}</div>
          <div class="mole-callout-body">{← content.mapM goB}</div>
        </aside>
      }

/-- An editorial callout box for scope notes, caveats, and pending-chapter notices. -/
@[directive]
def callout : DirectiveExpanderOf CalloutConfig
  | cfg, stxs => do
    unless cfg.kind ∈ ["note", "scope", "caution", "pending"] do
      throwError "Expected callout kind 'note', 'scope', 'caution', or 'pending', got {cfg.kind}"
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.callout $(quote cfg.kind) $(quote cfg.title)) #[$args,*])

/-! ## Scrollable table wrapper -/

block_extension Block.scroll where
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => content.mapM goB
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ _ content => do
      pure html%{
        <div class="mole-table-wrap">{← content.mapM goB}</div>
      }

/-- Wraps a wide table so it scrolls inside its own box on narrow screens rather than widening the
page. -/
@[directive]
def scroll : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.scroll #[$args,*])

/-! ## Game-hop chains -/

block_extension Block.hops where
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => content.mapM goB
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ _ content => do
      pure html%{
        <div class="mole-hops">{← content.mapM goB}</div>
      }

/-- Container for a vertical sequence of `hop` cards in a game-hopping proof. -/
@[directive]
def hops : DirectiveExpanderOf Unit
  | (), stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other Block.hops #[$args,*])

/-- Configuration for one card in a `hops` chain. -/
structure HopConfig where
  /-- Game or step label, such as `"Game 0 → Game 1"`. -/
  step : String
  /-- Short cost or status label shown on the right. -/
  cost : String

section
variable {m : Type → Type} [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m]
  [MonadError m]

instance : FromArgs HopConfig m where
  fromArgs := HopConfig.mk <$> .named' `step false <*> .namedD' `cost ""

end

block_extension Block.hop (step : String) (cost : String) where
  data := ToJson.toJson (step, cost)
  traverse _ _ _ := pure none
  toTeX := some fun _ goB _ _ content => content.mapM goB
  toHtml :=
    open Verso.Output.Html in
    some fun _ goB _ data content => do
      let .ok (step, cost) := FromJson.fromJson? (α := String × String) data
        | reportError s!"Invalid hop metadata: {data.compress}"; return .empty
      let costHtml :=
        if cost.isEmpty then Html.empty
        else html%{<span class="mole-hop-cost">{cost}</span>}
      pure html%{
        <div class="mole-hop">
          <div class="mole-hop-head">
            <span class="mole-hop-step">{step}</span>
            {costHtml}
          </div>
          <div class="mole-hop-body">{← content.mapM goB}</div>
        </div>
      }

/-- One game or transition card inside a `hops` chain. -/
@[directive]
def hop : DirectiveExpanderOf HopConfig
  | cfg, stxs => do
    let args ← stxs.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.hop $(quote cfg.step) $(quote cfg.cost)) #[$args,*])

/-! ## Inline status badges -/

/-- Configuration for a compact inline `badge` role. -/
structure BadgeConfig where
  /-- Visual tone: `"zero"`, `"proved"`, `"attack"`, `"sharp"`, `"assumed"`, or `"pending"`. -/
  kind : String

section
variable {m : Type → Type} [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m]
  [MonadError m]

instance : FromArgs BadgeConfig m where
  fromArgs := BadgeConfig.mk <$> .positional `kind .string

end

inline_extension Inline.badge (kind : String) where
  data := Json.str kind
  traverse _ _ _ := pure none
  toTeX := some fun goI _ _ content => content.mapM goI
  toHtml :=
    open Verso.Output.Html in
    some fun goI _ data content => do
      let .str kind := data
        | reportError s!"Invalid badge kind: {data.compress}"; return .empty
      pure html%{
        <span class={s!"mole-badge mole-badge-{kind}"}>{← content.mapM goI}</span>
      }

/-- A compact inline status pill for tables and summaries. -/
@[role]
def badge : RoleExpanderOf BadgeConfig
  | cfg, inls => do
    unless cfg.kind ∈ ["zero", "proved", "attack", "sharp", "assumed", "pending"] do
      throwError "Unknown badge kind '{cfg.kind}'"
    let args ← inls.mapM elabInline
    ``(Verso.Doc.Inline.other (Inline.badge $(quote cfg.kind)) #[$args,*])

/-! ## Static diagrams -/

private def draftEncCollisionHtml : String := r##"
<figure class="mole-figure">
  <div class="mole-figure-title">
    Two parses of the same 12 octets under <code>draftEnc</code>
  </div>
  <div class="mole-table-wrap mole-bytes-wrap">
    <table class="mole-bytes" aria-label="12-octet collision between spend and refund encodings">
      <thead>
        <tr class="mole-bytes-idx">
          <th class="mole-bytes-lbl">octet</th>
          <th>0</th><th>1</th><th>2</th><th>3</th>
          <th>4</th><th>5</th><th>6</th><th>7</th>
          <th>8</th><th>9</th><th>10</th><th>11</th>
        </tr>
      </thead>
      <tbody>
        <tr class="mole-bytes-hex">
          <td class="mole-bytes-lbl">bytes</td>
          <td>00</td><td>00</td><td>00</td><td>00</td>
          <td class="hi">00</td><td class="hi">06</td>
          <td>00</td><td>00</td>
          <td>00</td><td>00</td><td>00</td><td>00</td>
        </tr>
        <tr class="mole-bytes-parse">
          <td class="mole-bytes-lbl">spend</td>
          <td colspan="4" class="seg-a"><code>I2OSP(spend, 4)</code> = 0</td>
          <td colspan="4" class="seg-b"><code>I2OSP(maxTopUp, 4)</code> = 393216</td>
          <td colspan="2" class="seg-c"><code>lp(url)</code></td>
          <td colspan="2" class="seg-d"><code>lp(origin)</code></td>
        </tr>
        <tr class="mole-bytes-parse">
          <td class="mole-bytes-lbl">refund</td>
          <td colspan="4" class="seg-a"><code>I2OSP(amount, 4)</code> = 0</td>
          <td colspan="2" class="seg-warn"><code>len(r)</code> = 6</td>
          <td colspan="6" class="seg-e"><code>receipt</code> (6 zero octets)</td>
        </tr>
      </tbody>
    </table>
  </div>
  <div class="mole-bytes-sub">
    <div class="mole-bytes-tag">
      <span class="tag-pill tag-spend">01 00</span>
      <span><code>taggedEnc collidingSpend</code> (16 octets; trailing <code>00 00</code> for
      <code>lp(nonce)</code>)</span>
    </div>
    <div class="mole-bytes-tag">
      <span class="tag-pill tag-refund">03 00</span>
      <span><code>taggedEnc collidingRefund</code> (14 octets; distinct first octet)</span>
    </div>
  </div>
  <figcaption>
    In <code>collidingSpend</code>, the trailing nonce is empty (0 octets) and
    <code>maxTopUp</code> is 6 × 2<sup>16</sup> = 393,216. Its upper two octets
    (<code>00 06</code>) double as the two-octet receipt length of <code>collidingRefund</code>.
    Prepending <code>roleOctet</code> and <code>0x00</code> breaks the collision at octet 0.
  </figcaption>
</figure>
"##

private def endorsementFlowSvg : String := r##"
<figure class="mole-figure">
  <svg viewBox="0 0 680 236" role="img"
       aria-label="Salted proof-free VOLE-IHAT issuance and late-bound redemption flow"
       class="mole-svg">
    <defs>
      <marker id="mole-arr-e" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#355568"/>
      </marker>
    </defs>
    <rect x="20" y="14" width="130" height="34" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="85" y="36" text-anchor="middle" class="svg-role">Anchor (sk, pk)</text>
    <rect x="275" y="14" width="130" height="34" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.4"/>
    <text x="340" y="36" text-anchor="middle" class="svg-role">Client</text>
    <rect x="530" y="14" width="130" height="34" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="595" y="36" text-anchor="middle" class="svg-role">Moderator (m)</text>

    <line x1="85" y1="48" x2="85" y2="218" stroke="#c3d3dc" stroke-dasharray="4 4"/>
    <line x1="340" y1="48" x2="340" y2="218" stroke="#98b2c0" stroke-dasharray="4 4"/>
    <line x1="595" y1="48" x2="595" y2="218" stroke="#c3d3dc" stroke-dasharray="4 4"/>

    <rect x="24" y="60" width="312" height="72" rx="6" fill="#f8fafb" stroke="#dce5ea"/>
    <text x="34" y="75" class="svg-phase">1. ISSUANCE (proof-free, before choosing m)</text>
    <line x1="336" y1="94" x2="91" y2="94" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-e)"/>
    <text x="212" y="89" text-anchor="middle" class="svg-msg">c = Com(k, ctx_iss; r)</text>
    <line x1="89" y1="120" x2="334" y2="120" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-e)"/>
    <text x="212" y="115" text-anchor="middle" class="svg-msg">
      pack(salt, signBody(sk, tag, salt))
    </text>

    <rect x="344" y="142" width="312" height="72" rx="6" fill="#f8fafb" stroke="#dce5ea"/>
    <text x="354" y="157" class="svg-phase">2. REDEMPTION (late-bound, issuer-hiding)</text>
    <line x1="344" y1="176" x2="589" y2="176" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-e)"/>
    <text x="467" y="171" text-anchor="middle" class="svg-msg">
      req, (nf, pf)
    </text>
    <text x="467" y="193" text-anchor="middle" class="svg-note">
      binds anchorSet, L, ctx_iss, ctx_red, chal
    </text>
    <text x="467" y="206" text-anchor="middle" class="svg-note">
      nf = deriveNf(k, ctx_red, i), 0 ≤ i &lt; L
    </text>
  </svg>
  <figcaption>
    Issuance commits only to the per-Endorsement key <code>k</code> and shared
    <code>ctx_iss</code>; the Anchor signs <code>tag = tag(c, ctx_iss)</code> with a fresh salt and
    checks no issuance proof.
    Redemption binds the ordered Anchor Set, <code>presentation_limit</code> (<code>L</code>),
    <code>ctx_red = red(m)</code>, and <code>chal = digest(ctx_red, req)</code>.
  </figcaption>
</figure>
"##

private def credentialFlowSvg : String := r##"
<figure class="mole-figure">
  <svg viewBox="0 0 680 358" role="img"
       aria-label="Salted proof-free VOLE-ACT lifecycle and selective-failure tagging"
       class="mole-svg">
    <defs>
      <marker id="mole-arr-c" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#355568"/>
      </marker>
      <marker id="mole-arr-c-red" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#8a1f1f"/>
      </marker>
      <marker id="mole-arr-c-ok" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#145a3d"/>
      </marker>
    </defs>

    <!-- Phase bands (behind lifelines) -->
    <rect x="16" y="54" width="470" height="66" rx="6" fill="#f8fafb" stroke="#dce5ea"/>
    <rect x="16" y="128" width="470" height="56" rx="6" fill="#f8fafb" stroke="#dce5ea"/>
    <rect x="16" y="192" width="470" height="56" rx="6" fill="#f8fafb" stroke="#dce5ea"/>

    <!-- Role headers -->
    <rect x="20" y="12" width="130" height="32" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.4"/>
    <text x="85" y="32" text-anchor="middle" class="svg-role">Client</text>
    <rect x="336" y="12" width="150" height="32" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="411" y="32" text-anchor="middle" class="svg-role">Moderator (pk, sk)</text>
    <rect x="502" y="12" width="162" height="32" rx="6" fill="#f2f6f8" stroke="#98b2c0"/>
    <text x="583" y="32" text-anchor="middle" class="svg-role">State &amp; balance</text>

    <!-- Lifelines -->
    <line x1="85" y1="44" x2="85" y2="250" stroke="#98b2c0" stroke-dasharray="4 4"/>
    <line x1="411" y1="44" x2="411" y2="250" stroke="#c3d3dc" stroke-dasharray="4 4"/>

    <!-- Phase 1: Issuance -->
    <text x="98" y="68" class="svg-phase">1. ISSUANCE (proof-free, is_init = true)</text>
    <line x1="90" y1="86" x2="405" y2="86" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-c)"/>
    <text x="248" y="81" text-anchor="middle" class="svg-msg">c₀ = Com(nf₀, ctx, 0; o₀)</text>
    <line x1="406" y1="110" x2="91" y2="110" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-c)"/>
    <text x="248" y="105" text-anchor="middle" class="svg-msg">
      (salt₀, σ₀) · tag(c₀, salt₀, true, ctx, c)
    </text>

    <!-- Phase 2: Spend -->
    <text x="98" y="142" class="svg-phase">2. SPEND (atomic nullifier check, S5)</text>
    <line x1="90" y1="160" x2="405" y2="160" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-c)"/>
    <text x="248" y="155" text-anchor="middle" class="svg-msg">(nf₀, s, c', π)</text>
    <text x="248" y="175" text-anchor="middle" class="svg-note">
      c' = Com(nf', ctx, t'; o') · t+x = t'+s · t,x,t',s &lt; 2ʷ
    </text>

    <!-- Phase 3: Update or revocation -->
    <text x="98" y="206" class="svg-phase">3. UPDATE / REVOCATION (is_init = false)</text>
    <line x1="406" y1="224" x2="91" y2="224" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-c)"/>
    <text x="248" y="219" text-anchor="middle" class="svg-msg">
      (r, salt', σ') · at most once per spend
    </text>
    <text x="248" y="239" text-anchor="middle" class="svg-note">
      tag(c', salt', false, ctx, r) · Client checks t' + r &lt; 2ʷ
    </text>

    <!-- Right-side balance chain -->
    <rect x="502" y="56" width="162" height="60" rx="6" fill="#eef4f7" stroke="#98b2c0"/>
    <text x="583" y="74" text-anchor="middle" class="svg-phase">INITIAL CREDENTIAL</text>
    <text x="583" y="91" text-anchor="middle" class="svg-msg-sm">t = 0, x = c</text>
    <text x="583" y="106" text-anchor="middle" class="svg-note">
      balance c &lt; 2ʷ (16-bit: U16)
    </text>

    <line x1="583" y1="116" x2="583" y2="128" stroke="#355568" stroke-width="1.2"
          marker-end="url(#mole-arr-c)"/>

    <rect x="502" y="130" width="162" height="50" rx="6" fill="#f8fafb" stroke="#98b2c0"/>
    <text x="583" y="147" text-anchor="middle" class="svg-phase">LEDGER CHECK</text>
    <text x="583" y="162" text-anchor="middle" class="svg-msg-sm">(ctx, nf₀) ∉ seen</text>
    <text x="583" y="174" text-anchor="middle" class="svg-note">record nf₀, spend s ≤ c</text>

    <line x1="583" y1="180" x2="583" y2="191" stroke="#355568" stroke-width="1.2"
          marker-end="url(#mole-arr-c)"/>

    <rect x="502" y="193" width="162" height="25" rx="5" fill="#e6f4ee" stroke="#9bcab3"/>
    <text x="583" y="209" text-anchor="middle" class="svg-msg-sm svg-ok">
      bal' = c − s + r (chain)
    </text>
    <rect x="502" y="222" width="162" height="25" rx="5" fill="#fbeaea" stroke="#d9a7a7"/>
    <text x="583" y="238" text-anchor="middle" class="svg-msg-sm svg-warn">
      bal' = 0 → revoked (S6)
    </text>

    <!-- Phase 4: Selective-failure tagging -->
    <rect x="16" y="262" width="648" height="86" rx="6" fill="#f8fafb" stroke="#cfdce3"/>
    <text x="28" y="278" class="svg-phase">
      4. SELECTIVE-FAILURE TAGGING (P_CRED · paired presentation and update)
    </text>

    <rect x="28" y="288" width="176" height="48" rx="5" fill="#e6f0f5" stroke="#6f90a2"/>
    <text x="116" y="305" text-anchor="middle" class="svg-msg-sm">presentPair(0, 1, chal, 0)</text>
    <text x="116" y="320" text-anchor="middle" class="svg-note">hidden bit b swaps order</text>
    <text x="116" y="331" text-anchor="middle" class="svg-note">returns (p₁, p₂)</text>

    <line x1="204" y1="312" x2="226" y2="312" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-c)"/>

    <rect x="228" y="288" width="170" height="48" rx="5" fill="#fcf3e3" stroke="#d4b170"/>
    <text x="313" y="305" text-anchor="middle" class="svg-msg-sm">updatePair(upd, none)</text>
    <text x="313" y="320" text-anchor="middle" class="svg-note">p₁ gets valid update (r = 0)</text>
    <text x="313" y="331" text-anchor="middle" class="svg-note">p₂ is withheld (none)</text>

    <line x1="398" y1="302" x2="424" y2="299" stroke="#8a1f1f" stroke-width="1.3"
          marker-end="url(#mole-arr-c-red)"/>
    <line x1="398" y1="322" x2="424" y2="325" stroke="#145a3d" stroke-width="1.3"
          marker-end="url(#mole-arr-c-ok)"/>

    <rect x="426" y="286" width="226" height="24" rx="5" fill="#fbeaea" stroke="#d9a7a7"/>
    <text x="539" y="302" text-anchor="middle" class="svg-msg-sm svg-warn">
      .individual: probe C₀ → Adv = 1
    </text>
    <rect x="426" y="314" width="226" height="24" rx="5" fill="#e6f4ee" stroke="#9bcab3"/>
    <text x="539" y="330" text-anchor="middle" class="svg-msg-sm svg-ok">
      .joint / .retire: idle → ≤ sim₀ + sim₁
    </text>
  </svg>
  <figcaption>
    Top: a VOLE-ACT Credential splits its balance <code>t + x</code> between the committed credit
    <code>t</code> and the signed tag amount <code>x</code>; initial issuance sets
    <code>is_init = true</code> and carries no proof, while each spend reveals <code>nf</code> and
    proves <code>spendRel</code> over the integers. Bottom: answering only one of two paired
    presentations links Client 0 in 7 queries under <code>PairRule.individual</code>;
    <code>.joint</code> (which also requires <code>sameRefund</code>) and <code>.retire</code>
    leave both Clients idle.
  </figcaption>
</figure>
"##

private def moderationFlowSvg : String := r##"
<figure class="mole-figure">
  <svg viewBox="0 0 680 296" role="img"
       aria-label="Moderation protocol message flow through the Client"
       class="mole-svg">
    <defs>
      <marker id="mole-arr-m" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="7" markerHeight="7" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#355568"/>
      </marker>
    </defs>
    <rect x="20" y="12" width="140" height="34" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="90" y="34" text-anchor="middle" class="svg-role">Relying Party (r)</text>
    <rect x="275" y="12" width="130" height="34" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.4"/>
    <text x="340" y="34" text-anchor="middle" class="svg-role">Client / Adv</text>
    <rect x="520" y="12" width="140" height="34" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="590" y="34" text-anchor="middle" class="svg-role">Moderator (m)</text>

    <line x1="90" y1="46" x2="90" y2="278" stroke="#c3d3dc" stroke-dasharray="4 4"/>
    <line x1="340" y1="46" x2="340" y2="278" stroke="#98b2c0" stroke-dasharray="4 4"/>
    <line x1="590" y1="46" x2="590" y2="278" stroke="#c3d3dc" stroke-dasharray="4 4"/>

    <line x1="94" y1="76" x2="334" y2="76" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="214" y="70" text-anchor="middle" class="svg-msg">1. challenge → (params, ctx)</text>
    <text x="214" y="89" text-anchor="middle" class="svg-note">issue .spend under keyOf r</text>

    <line x1="344" y1="114" x2="584" y2="114" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="464" y="108" text-anchor="middle" class="svg-msg">
      2. present(origin, p, ctx, nf, imm)
    </text>
    <line x1="586" y1="142" x2="346" y2="142" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="464" y="136" text-anchor="middle" class="svg-msg">
      receipt tag rt (logs opt. upd)
    </text>
    <text x="464" y="155" text-anchor="middle" class="svg-note">
      PresentOk; verify .spend, issue .receipt (≤ 2 queries)
    </text>

    <line x1="336" y1="182" x2="96" y2="182" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="214" y="176" text-anchor="middle" class="svg-msg">3. deliver(r, receipt) → ok</text>
    <text x="214" y="195" text-anchor="middle" class="svg-note">
      DeliverOk; verify .receipt; open session
    </text>

    <line x1="94" y1="224" x2="334" y2="224" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="214" y="218" text-anchor="middle" class="svg-msg">
      4. authorize(r, rec, amt) → rctx
    </text>
    <text x="214" y="237" text-anchor="middle" class="svg-note">
      AuthorizeOk; issue .refund under keyOf r
    </text>

    <line x1="344" y1="258" x2="584" y2="258" stroke="#355568" stroke-width="1.5"
          marker-end="url(#mole-arr-m)"/>
    <text x="464" y="252" text-anchor="middle" class="svg-msg">
      5. finalize(receipt, refund?) → amt?
    </text>
    <text x="464" y="271" text-anchor="middle" class="svg-note">
      CapOk; verify .refund (or defaultRefund); applyUpdate
    </text>
  </svg>
  <figcaption>
    Every step of <code>Moderation.handler</code> passes through the Client (played by the
    adversary). The Relying Party and Moderator share key index <code>i = keyOf r</code>, with
    <code>m = moderatorOf i</code>; <code>corrupt</code> and <code>forge</code> give the adversary
    adaptive compromise of chosen Relying Parties.
  </figcaption>
</figure>
"##

private def composedFlowSvg : String := r##"
<figure class="mole-figure">
  <svg viewBox="0 0 680 344" role="img"
       aria-label="Three-layer MOLE composition, reduction cuts, and two-bit privacy hop"
       class="mole-svg">
    <defs>
      <marker id="mole-arr-x" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#355568"/>
      </marker>
      <marker id="mole-arr-x-cut" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#8f681c"/>
      </marker>
      <marker id="mole-arr-x-ok" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#145a3d"/>
      </marker>
    </defs>

    <!-- Panel 1: Joint three-layer security game -->
    <text x="16" y="22" class="svg-phase">
      1. JOINT SECURITY GAME (Config.jointGame) &amp; SINGLE-LAYER REDUCTION CUTS
    </text>

    <!-- Layer 1: Endorsements -->
    <rect x="16" y="34" width="176" height="104" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="104" y="53" text-anchor="middle" class="svg-role">Anchors (Fin N)</text>
    <text x="104" y="67" text-anchor="middle" class="svg-phase">ENDORSEMENTS · ihat</text>
    <text x="104" y="85" text-anchor="middle" class="svg-msg-sm">endorse → omufOracle</text>
    <text x="104" y="100" text-anchor="middle" class="svg-note">endLedger m (≤ L · grants)</text>
    <text x="104" y="114" text-anchor="middle" class="svg-note">N honest; PolicyHonest</text>
    <text x="104" y="128" text-anchor="middle" class="svg-note">S1, S2 · S3a/b (bindingExp)</text>

    <!-- Layer 2: Credentials -->
    <rect x="252" y="34" width="176" height="104" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.3"/>
    <text x="340" y="53" text-anchor="middle" class="svg-role">Moderators (Fin M)</text>
    <text x="340" y="67" text-anchor="middle" class="svg-phase">U16 CREDENTIALS · act</text>
    <text x="340" y="85" text-anchor="middle" class="svg-msg-sm">credCtx m · initBal m</text>
    <text x="340" y="100" text-anchor="middle" class="svg-note">seen, pending, updCache</text>
    <text x="340" y="114" text-anchor="middle" class="svg-note">maxAllowedTopUp m r</text>
    <text x="340" y="128" text-anchor="middle" class="svg-note">corruptModerator (leaks RPs)</text>

    <!-- Layer 3: Moderation -->
    <rect x="488" y="34" width="176" height="104" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="576" y="53" text-anchor="middle" class="svg-role">Relying Parties</text>
    <text x="576" y="67" text-anchor="middle" class="svg-phase">HTTP MODERATION · auth</text>
    <text x="576" y="85" text-anchor="middle" class="svg-msg-sm">keyOf r · Fixes · CapOk</text>
    <text x="576" y="100" text-anchor="middle" class="svg-note">challenge, deliver, authorize</text>
    <text x="576" y="114" text-anchor="middle" class="svg-note">corruptRP, forge</text>
    <text x="576" y="128" text-anchor="middle" class="svg-note">S5, S7–S10b · S6 (revGame)</text>

    <!-- Cross-layer handoffs -->
    <line x1="194" y1="78" x2="249" y2="78" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-x)"/>
    <text x="222" y="70" text-anchor="middle" class="svg-msg-sm">redeem</text>
    <text x="222" y="92" text-anchor="middle" class="svg-note">initBal m</text>
    <text x="222" y="105" text-anchor="middle" class="svg-note">RedeemLink</text>

    <line x1="430" y1="74" x2="485" y2="74" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-x)"/>
    <text x="458" y="66" text-anchor="middle" class="svg-msg-sm">spend</text>
    <line x1="486" y1="96" x2="431" y2="96" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-x)"/>
    <text x="458" y="109" text-anchor="middle" class="svg-msg-sm">finalize</text>
    <text x="458" y="122" text-anchor="middle" class="svg-note">SpendLink</text>

    <!-- Reduction cut line and arrows -->
    <line x1="16" y1="153" x2="664" y2="153" stroke="#c9a864" stroke-dasharray="5 4"/>
    <line x1="104" y1="138" x2="104" y2="165" stroke="#8f681c" stroke-width="1.4"
          marker-end="url(#mole-arr-x-cut)"/>
    <line x1="340" y1="138" x2="340" y2="165" stroke="#8f681c" stroke-width="1.4"
          marker-end="url(#mole-arr-x-cut)"/>
    <line x1="576" y1="138" x2="576" y2="165" stroke="#8f681c" stroke-width="1.4"
          marker-end="url(#mole-arr-x-cut)"/>

    <!-- Three single-layer reduction boxes -->
    <rect x="16" y="168" width="176" height="54" rx="6" fill="#fcf3e3" stroke="#d4b170"/>
    <text x="104" y="185" text-anchor="middle" class="svg-msg-sm"
          font-weight="600">ihatAdv m A</text>
    <text x="104" y="199" text-anchor="middle" class="svg-note">→ ihatOneMoreAdv</text>
    <text x="104" y="213" text-anchor="middle" class="svg-note">≤ q queries · ≤ q proofs</text>

    <text x="222" y="200" text-anchor="middle" class="svg-role">+</text>

    <rect x="252" y="168" width="176" height="54" rx="6" fill="#fcf3e3" stroke="#d4b170"/>
    <text x="340" y="185" text-anchor="middle" class="svg-msg-sm"
          font-weight="600">actAdv m A</text>
    <text x="340" y="199" text-anchor="middle" class="svg-note">→ actConservationAdv</text>
    <text x="340" y="213" text-anchor="middle" class="svg-note">≤ 2q queries · no M loss</text>

    <text x="458" y="200" text-anchor="middle" class="svg-role">+</text>

    <rect x="488" y="168" width="176" height="54" rx="6" fill="#fcf3e3" stroke="#d4b170"/>
    <text x="576" y="185" text-anchor="middle" class="svg-msg-sm"
          font-weight="600">authAdv A</text>
    <text x="576" y="199" text-anchor="middle" class="svg-note">→ ufAdv / eufAdv / collAdv</text>
    <text x="576" y="213" text-anchor="middle" class="svg-note">≤ max(2, maxRps)·q queries</text>

    <!-- Panel 2: Two-bit privacy hop -->
    <rect x="16" y="238" width="648" height="94" rx="6" fill="#f8fafb" stroke="#cfdce3"/>
    <text x="28" y="254" class="svg-phase">
      2. TWO-BIT PRIVACY HOP (e2ePrivGame · all Anchors, Moderators, and RPs collude)
    </text>

    <rect x="28" y="266" width="136" height="54" rx="5" fill="#e6f0f5" stroke="#6f90a2"/>
    <text x="96" y="281" text-anchor="middle" class="svg-note">(bEnd, bCred)</text>
    <text x="96" y="297" text-anchor="middle" class="svg-msg">(false, false)</text>
    <text x="96" y="311" text-anchor="middle" class="svg-note">left sched · left pair</text>

    <line x1="166" y1="293" x2="269" y2="293" stroke="#145a3d" stroke-width="1.4"
          marker-end="url(#mole-arr-x-ok)"/>
    <text x="218" y="284" text-anchor="middle" class="svg-msg-sm svg-ok">e2e_ihat_hop</text>
    <text x="218" y="306" text-anchor="middle" class="svg-note">≤ 2 · E[ihatSimAdv]</text>
    <text x="218" y="318" text-anchor="middle" class="svg-note">over e2ePrep snap</text>

    <rect x="272" y="266" width="136" height="54" rx="5" fill="#eef4f7" stroke="#355568"/>
    <text x="340" y="281" text-anchor="middle" class="svg-note">hybrid</text>
    <text x="340" y="297" text-anchor="middle" class="svg-msg">(true, false)</text>
    <text x="340" y="311" text-anchor="middle" class="svg-note">right sched · left pair</text>

    <line x1="410" y1="293" x2="513" y2="293" stroke="#145a3d" stroke-width="1.4"
          marker-end="url(#mole-arr-x-ok)"/>
    <text x="462" y="284" text-anchor="middle" class="svg-msg-sm svg-ok">e2e_act_hop</text>
    <text x="462" y="306" text-anchor="middle" class="svg-note">≤ 2 · actSimAdvMax</text>
    <text x="462" y="318" text-anchor="middle" class="svg-note">rule ≠ .individual</text>

    <rect x="516" y="266" width="136" height="54" rx="5" fill="#e6f4ee" stroke="#9bcab3"/>
    <text x="584" y="281" text-anchor="middle" class="svg-note">(bEnd, bCred)</text>
    <text x="584" y="297" text-anchor="middle" class="svg-msg">(true, true)</text>
    <text x="584" y="311" text-anchor="middle" class="svg-note">right sched · right pair</text>
  </svg>
  <figcaption>
    Top: <code>JInv</code> joins the three layers through <code>RedeemLink</code>,
    <code>SpendLink</code>, and <code>CorruptLink</code>. Each computable reduction simulates the
    other two layers internally (<code>actAdv</code> requires <code>oneUpdate = true</code>;
    <code>bindingRedAt</code> is oracle-free; <code>revGame</code> uses <code>revActAdv</code> and
    <code>revAuthAdv</code>), and a union bound sums the three advantages for
    <code>e2e_rate_limit_u16</code>. Bottom: <code>e2ePrivGame</code> flips <code>bEnd</code>
    first, then <code>bCred</code>, giving the two-hop unlinkability bound.
  </figcaption>
</figure>
"##

private def requestBindingFlowSvg : String := r##"
<figure class="mole-figure">
  <svg viewBox="0 0 680 364" role="img"
       aria-label="Request-binding modes, Mode 2 sender-binding flow, and key separation"
       class="mole-svg">
    <defs>
      <marker id="mole-arr-r" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#355568"/>
      </marker>
      <marker id="mole-arr-r-ok" viewBox="0 0 10 10" refX="9" refY="5"
              markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
        <path d="M 0 1.2 L 9.5 5 L 0 8.8 z" fill="#145a3d"/>
      </marker>
    </defs>

    <!-- Panel 1: Two request-binding modes -->
    <text x="16" y="21" class="svg-phase">
      1. TWO REQUEST-BINDING MODES
    </text>

    <rect x="16" y="29" width="316" height="62" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.3"/>
    <text x="174" y="48" text-anchor="middle" class="svg-role">Mode 1: MOLE-only</text>
    <text x="174" y="64" text-anchor="middle" class="svg-note">
      Single proof binds request &amp; proves quota
    </text>
    <text x="174" y="79" text-anchor="middle" class="svg-msg-sm svg-ok">
      MoleSpec.RequestBinding.MoleOnly (checked here)
    </text>

    <rect x="346" y="29" width="318" height="62" rx="6" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.3"/>
    <text x="505" y="48" text-anchor="middle" class="svg-role">Mode 2: MOLE + sender auth</text>
    <text x="505" y="64" text-anchor="middle" class="svg-note">
      Receipt + external proof (RFC 9421, TLS, DPoP, cookie)
    </text>
    <text x="505" y="79" text-anchor="middle" class="svg-msg-sm svg-ok">
      MoleSpec.RequestBinding.Sender (checked here)
    </text>

    <!-- Panel 2: Mode 2 message flow -->
    <text x="16" y="113" class="svg-phase">
      2. MODE 2 FLOW (challenge → moderate → authn / post)
    </text>

    <rect x="16" y="123" width="150" height="36" rx="5" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="91" y="139" text-anchor="middle" class="svg-role">Moderator</text>
    <text x="91" y="152" text-anchor="middle" class="svg-note">holds k (never k_rp)</text>

    <rect x="265" y="123" width="150" height="36" rx="5" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="340" y="139" text-anchor="middle" class="svg-role">Sender / Client</text>
    <text x="340" y="152" text-anchor="middle" class="svg-note">honest j · corrupt e · none</text>

    <rect x="514" y="123" width="150" height="36" rx="5" fill="#e6f0f5" stroke="#355568"
          stroke-width="1.2"/>
    <text x="589" y="139" text-anchor="middle" class="svg-role">Relying Party</text>
    <text x="589" y="152" text-anchor="middle" class="svg-note">holds k, k_rp · used</text>

    <line x1="91" y1="159" x2="91" y2="254" stroke="#b8cad4" stroke-dasharray="3 3"/>
    <line x1="340" y1="159" x2="340" y2="254" stroke="#b8cad4" stroke-dasharray="3 3"/>
    <line x1="589" y1="159" x2="589" y2="254" stroke="#b8cad4" stroke-dasharray="3 3"/>

    <!-- Step 1: challenge -->
    <line x1="586" y1="182" x2="343" y2="182" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-r)"/>
    <text x="465" y="175" text-anchor="middle" class="svg-msg-sm">
      1. challenge who → (n, com?, sc)
    </text>
    <text x="465" y="195" text-anchor="middle" class="svg-note">
      sc tags Msg.spend n com? under k
    </text>

    <!-- Step 2: moderate -->
    <line x1="337" y1="200" x2="94" y2="200" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-r)"/>
    <text x="215" y="193" text-anchor="middle" class="svg-msg-sm">
      2. moderate (n, com?, sc, pb)
    </text>
    <line x1="94" y1="220" x2="337" y2="220" stroke="#355568" stroke-width="1.4"
          marker-end="url(#mole-arr-r)"/>
    <text x="215" y="233" text-anchor="middle" class="svg-msg-sm">
      rc = tag(Msg.receipt n com? sc pb)
    </text>
    <text x="215" y="246" text-anchor="middle" class="svg-note">
      any payer · sees com?, pb, and k
    </text>

    <!-- Step 3: post -->
    <line x1="343" y1="234" x2="586" y2="234" stroke="#145a3d" stroke-width="1.4"
          marker-end="url(#mole-arr-r-ok)"/>
    <text x="465" y="227" text-anchor="middle" class="svg-msg-sm svg-ok">
      3. post who (hdr, body) ev?
    </text>
    <text x="465" y="247" text-anchor="middle" class="svg-note">
      body = (n, com?, sc, pb, rc) · check pb, used, ev
    </text>

    <!-- Panel 3: Binding modes and key separation -->
    <text x="16" y="274" class="svg-phase">
      3. SENDER-BINDING MODES &amp; KEY SEPARATION
    </text>

    <rect x="16" y="282" width="206" height="70" rx="6" fill="#e6f4ee" stroke="#9bcab3"/>
    <text x="119" y="299" text-anchor="middle" class="svg-msg-sm svg-ok"
          font-weight="600">Mode.keep (stateful)</text>
    <text x="119" y="315" text-anchor="middle" class="svg-note">
      com? = none · stores chal[n]
    </text>
    <text x="119" y="329" text-anchor="middle" class="svg-note">
      Prop. 1: Pr = 0 (even bad Mod)
    </text>
    <text x="119" y="343" text-anchor="middle" class="svg-note">
      Prop. 3: Adv = 0 (incl. none vs some)
    </text>

    <rect x="237" y="282" width="206" height="70" rx="6" fill="#eef4f7" stroke="#6f90a2"/>
    <text x="340" y="299" text-anchor="middle" class="svg-msg-sm"
          font-weight="600">Mode.commit (no chal[n])</text>
    <text x="340" y="315" text-anchor="middle" class="svg-note">
      always some c (Option id) · k_rp ⊥ k
    </text>
    <text x="340" y="329" text-anchor="middle" class="svg-note">
      Prop. 1: euf+bind / bad Mod: PRF+q·vq
    </text>
    <text x="340" y="343" text-anchor="middle" class="svg-note">
      Prop. 3: ≤ PRF₀ + q·hide + PRF₁ (opt)
    </text>

    <rect x="458" y="282" width="206" height="70" rx="6" fill="#fbeaea" stroke="#d29a9a"/>
    <text x="561" y="299" text-anchor="middle" class="svg-msg-sm svg-warn"
          font-weight="600">Broken variants</text>
    <text x="561" y="315" text-anchor="middle" class="svg-note">
      unbound / omitUnauth: Pr = 1
    </text>
    <text x="561" y="329" text-anchor="middle" class="svg-note">
      k_rp = k: Adv = 1 − sameSaltBind
    </text>
    <text x="561" y="343" text-anchor="middle" class="svg-note">
      no body cover: swap Pr = 1
    </text>
  </svg>
  <figcaption>
    Top: both request-binding modes are checked in this chapter—Mode 1 uses one MOLE proof
    (Endorsement redemption or Credential spend, with no separate sender credential) to sign an
    RFC 9421 request, while Mode 2 ties a MOLE Receipt to a separate sender credential. Middle: in
    Mode 2, the Relying Party issues <code>(n, com?, sc)</code>, any
    Credential holder may obtain <code>rc</code> (also authenticating the 32-octet
    <code>presentation_binding</code> <code>pb</code>) from the Moderator, and <code>post</code>
    delivers <code>body</code> with optional sender evidence <code>ev</code>. Bottom:
    <code>Mode.keep</code> stores <code>chal[n]</code> locally and sends no commitment;
    <code>Mode.commit</code> drops <code>chal[n]</code> (still keeping the spent-nonce list
    <code>used</code>) and puts a mandatory commitment to <code>Option SenderId</code> (using the
    reserved <code>"none" || 0x00</code> sentinel for unauthenticated requests) in every spend
    context, salted under an independent RP-only key <code>k_rp</code>, hiding authenticated vs.
    unauthenticated requests and staying bound even against a malicious Moderator holding
    <code>k</code> (under a salt-keyed MAC assumption; the ablated
    <code>Mode.commitOmitUnauth</code> keeps the 1-bit omission leak and stripping attack). In both
    modes, sender-level Property 1 (<code>Bound</code>) requires <code>DistinctIds</code>;
    identifier-level <code>BoundId</code> and two-way <code>RejectsAuthMismatch</code> do not.
  </figcaption>
</figure>
"##

block_extension Block.staticFigure (which : String) where
  data := Json.str which
  traverse _ _ _ := pure none
  toTeX := some fun _ _ _ _ _ => pure .empty
  toHtml :=
    open Verso.Output.Html in
    some fun _ _ _ data _ => do
      match data with
      | .str "draftEnc" => pure (Html.raw draftEncCollisionHtml)
      | .str "endorsementFlow" => pure (Html.raw endorsementFlowSvg)
      | .str "credentialFlow" => pure (Html.raw credentialFlowSvg)
      | .str "moderationFlow" => pure (Html.raw moderationFlowSvg)
      | .str "composedFlow" => pure (Html.raw composedFlowSvg)
      | .str "requestBindingFlow" => pure (Html.raw requestBindingFlowSvg)
      | _ => reportError s!"Unknown static figure: {data.compress}"; pure .empty

/-- Render the 12-octet `draftEnc` collision figure. -/
@[block_command]
def draftEncFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "draftEnc") #[])

/-- Render the VOLE-IHAT issuance and redemption flow figure. -/
@[block_command]
def endorsementFlowFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "endorsementFlow") #[])

/-- Render the VOLE-ACT lifecycle and selective-failure tagging figure. -/
@[block_command]
def credentialFlowFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "credentialFlow") #[])

/-- Render the Moderation protocol message-flow figure. -/
@[block_command]
def moderationFlowFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "moderationFlow") #[])

/-- Render the three-layer composition, reduction-cut, and two-bit privacy-hop figure. -/
@[block_command]
def composedFlowFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "composedFlow") #[])

/-- Render the request-binding modes and Mode 2 sender-binding flow figure. -/
@[block_command]
def requestBindingFlowFigure : BlockCommandOf Unit
  | () => ``(Verso.Doc.Block.other (Block.staticFigure "requestBindingFlow") #[])

/-! ## Book-wide stylesheet -/

/-- Restrained editorial CSS layered on top of Verso's default manual theme. Selectors on
`table.tabular` and `.namedocs` are scoped under `main` so they deterministically override
extension stylesheets regardless of `HashSet` emission order. -/
def css : CSS := CSS.mk r##"
:root {
  --verso-content-max-width: 52rem;
  --verso-text-color: #1c242b;
  --verso-structure-color: #15222c;
  --verso-code-color: #1a2732;
  --verso-code-font-family: ui-monospace, "SFMono-Regular", Menlo, Consolas,
    "Liberation Mono", monospace;
  --verso-tooltip-bg-color: #f4f7f9;
  --verso-tooltip-border-color: #6f90a2;
  --verso-tooltip-separator-color: #cddae1;
  --verso-selected-color: #e2eef5;
}

body {
  font-family: var(--verso-text-font-family);
  color: var(--verso-text-color);
  background: #ffffff;
}

#toc .split-toc li a code,
#toc .split-toc td a code {
  font-size: 0.78rem;
  overflow-wrap: anywhere;
}

header {
  border-bottom: 1px solid #dce5ea;
  box-shadow: 0 1px 4px rgb(21 34 44 / 5%);
}

header .header-title {
  font-size: 1.35rem;
  letter-spacing: -0.01em;
  color: #15222c;
  padding-left: var(--verso--content-padding-x);
  box-sizing: border-box;
}

main p, main li, main dt, main dd {
  line-height: 1.55;
}

main h1 {
  letter-spacing: -0.015em;
  color: #15222c;
}

main section > h2 {
  margin-top: 2.25rem;
  padding-bottom: 0.3rem;
  border-bottom: 1px solid #dce5ea;
  color: #15222c;
}

main section > h3 {
  margin-top: 1.65rem;
  color: #243b4a;
}

main a {
  color: #1f5475;
}

main a:hover {
  color: #12364d;
}

/* Inline and block code (exclude Verso's code.math wrappers for KaTeX) */
main :not(pre) > code:not(.hl):not(.math) {
  background: #f2f5f7;
  border: 1px solid #e1e8ec;
  border-radius: 0.25rem;
  padding: 0.06rem 0.28rem;
  font-size: 0.87em;
  overflow-wrap: break-word;
}

main code.math.display {
  display: block;
  max-width: 100%;
}

main .katex-display {
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  margin: 0.75rem 0;
  padding: 0.2rem 0;
}

main code.hl.lean.inline {
  font-size: 0.89em;
}

main code.hl.lean.block,
main pre.hl.lean.block,
main section > pre,
main div.paragraph > pre {
  background: #f8fafb;
  border: 1px solid #dce5ea;
  border-radius: 0.45rem;
  padding: 0.75rem 1rem;
  margin-left: 0;
  margin-right: 0;
  font-size: 0.88rem;
  line-height: 1.48;
  overflow-x: auto;
  box-sizing: border-box;
  max-width: 100%;
}

main .namedocs code.hl.lean.block,
main .namedocs pre.hl.lean.block {
  background: transparent;
  border: none;
  border-radius: 0;
  padding: 0;
}

/* Docstring cards */
main .namedocs {
  border-color: #98b2c0;
  background: #ffffff;
  box-shadow: 0 1px 2px rgb(21 34 44 / 4%);
}

main .namedocs .signature {
  margin-right: var(--verso--box-padding) !important;
  overflow-x: auto;
  font-size: 0.87rem;
  line-height: 1.42;
}

main .namedocs .label {
  color: #2c4a5c;
  font-weight: 600;
  font-size: 0.75rem;
  letter-spacing: 0.02em;
  background: #f4f7f9;
}

main .namedocs .text {
  border-top-color: #cddae1;
  font-size: 0.96rem;
}

/* Tables */
.mole-table-wrap {
  width: 100%;
  overflow-x: auto;
  margin: 1.35rem 0;
  -webkit-overflow-scrolling: touch;
}

.mole-table-wrap > table.tabular {
  margin: 0;
}

main table.tabular {
  width: 100%;
  border-collapse: collapse;
  border-spacing: 0;
  margin: 1.35rem 0;
  font-size: 0.875rem;
  line-height: 1.42;
  border-top: 2px solid #6f90a2;
  border-bottom: 1.5px solid #6f90a2;
}

main table.tabular thead th {
  background: #f2f6f8;
  color: #15222c;
  font-weight: 600;
  border-bottom: 1.5px solid #98b2c0;
  padding: 0.55rem 0.65rem;
  text-align: left;
  vertical-align: bottom;
}

main table.tabular td {
  padding: 0.5rem 0.65rem;
  border-bottom: 1px solid #e3ebf0;
  vertical-align: top;
  overflow-wrap: break-word;
}

main table.tabular tr:last-child td {
  border-bottom: none;
}

main table.tabular tr:nth-child(even) td {
  background: #fafcfd;
}

main table.tabular tr:hover td {
  background: #f3f7fa;
}

main table.tabular td code,
main table.tabular th code {
  font-size: 0.81em;
  overflow-wrap: break-word;
  word-break: normal;
}

/* Callouts */
.mole-callout {
  margin: 1.35rem 0;
  padding: 0.85rem 1.05rem;
  border-radius: 0 0.4rem 0.4rem 0;
  border: 1px solid #d5e0e6;
  border-left: 4px solid #4a748c;
  background: #f6f9fb;
  font-size: 0.94rem;
}

.mole-callout-title {
  font-family: var(--verso-structure-font-family);
  font-weight: 600;
  font-size: 0.88rem;
  letter-spacing: 0.01em;
  color: #213e50;
  margin-bottom: 0.35rem;
}

.mole-callout-body > :first-child {
  margin-top: 0;
}

.mole-callout-body > :last-child {
  margin-bottom: 0;
}

.mole-callout-scope {
  border-left-color: #3f6e8a;
  background: #f4f8fa;
}

.mole-callout-caution {
  border-color: #e6d5b8;
  border-left-color: #b57614;
  background: #fcf9f2;
}

.mole-callout-caution .mole-callout-title {
  color: #7c4f09;
}

.mole-callout-pending {
  border-color: #d6d3e6;
  border-left-color: #675c96;
  background: #f8f7fc;
}

.mole-callout-pending .mole-callout-title {
  color: #463d6e;
}

/* Game-hop chains */
.mole-hops {
  position: relative;
  margin: 1.4rem 0;
  padding-left: 1.25rem;
  border-left: 2px solid #98b2c0;
  display: flex;
  flex-direction: column;
  gap: 0.7rem;
}

.mole-hop {
  position: relative;
  border: 1px solid #cfdce3;
  border-radius: 0.4rem;
  background: #fbfdfe;
  padding: 0.65rem 0.9rem;
}

.mole-hop::before {
  content: "";
  position: absolute;
  left: calc(-1.25rem - 6px);
  top: 1rem;
  width: 8px;
  height: 8px;
  border-radius: 50%;
  background: #355568;
  border: 2px solid #ffffff;
}

.mole-hop-head {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: baseline;
  gap: 0.5rem;
  margin-bottom: 0.3rem;
}

.mole-hop-step {
  font-family: var(--verso-structure-font-family);
  font-weight: 600;
  font-size: 0.92rem;
  color: #15222c;
}

.mole-hop-cost {
  font-family: var(--verso-code-font-family);
  font-size: 0.78rem;
  color: #21455c;
  background: #e9f1f5;
  border: 1px solid #c5d6e0;
  border-radius: 999px;
  padding: 0.1rem 0.55rem;
  white-space: nowrap;
}

.mole-hop-body {
  font-size: 0.92rem;
}

.mole-hop-body > :first-child {
  margin-top: 0;
}

.mole-hop-body > :last-child {
  margin-bottom: 0;
}

/* Status badges */
.mole-badge {
  display: inline-block;
  font-family: var(--verso-structure-font-family);
  font-size: 0.74rem;
  font-weight: 600;
  line-height: 1.25;
  padding: 0.12rem 0.45rem;
  border-radius: 999px;
  border: 1px solid transparent;
  white-space: nowrap;
  vertical-align: baseline;
}

.mole-badge-zero {
  background: #e6f4ee;
  color: #145a3d;
  border-color: #b7decb;
}

.mole-badge-proved {
  background: #e8f1f6;
  color: #1b4965;
  border-color: #bdd3e0;
}

.mole-badge-attack {
  background: #fbeaea;
  color: #8a1f1f;
  border-color: #ecc1c1;
}

.mole-badge-sharp {
  background: #fcf3e3;
  color: #7d4e08;
  border-color: #ead0a1;
}

.mole-badge-assumed {
  background: #f0f2f4;
  color: #3a4650;
  border-color: #cfd6dc;
}

.mole-badge-pending {
  background: #f1eff9;
  color: #4b407a;
  border-color: #d2cbe8;
}

/* Figures and byte-layout table */
.mole-figure {
  margin: 1.5rem 0;
  padding: 1rem 1.05rem 0.85rem;
  border: 1px solid #cfdce3;
  border-radius: 0.5rem;
  background: #fcfdfe;
}

.mole-figure-title {
  font-family: var(--verso-structure-font-family);
  font-weight: 600;
  font-size: 0.92rem;
  color: #15222c;
  margin-bottom: 0.65rem;
}

.mole-figure figcaption {
  margin-top: 0.65rem;
  font-size: 0.84rem;
  line-height: 1.45;
  color: #465764;
}

.mole-svg {
  display: block;
  width: 100%;
  height: auto;
}

.mole-svg .svg-role {
  font-family: var(--verso-structure-font-family);
  font-size: 13px;
  font-weight: 600;
  fill: #15222c;
}

.mole-svg .svg-phase {
  font-family: var(--verso-structure-font-family);
  font-size: 9.5px;
  font-weight: 700;
  letter-spacing: 0.04em;
  fill: #4b687a;
}

.mole-svg .svg-msg {
  font-family: var(--verso-code-font-family);
  font-size: 10.5px;
  fill: #15222c;
}

.mole-svg .svg-msg-sm {
  font-family: var(--verso-code-font-family);
  font-size: 9.2px;
  fill: #15222c;
}

.mole-svg .svg-ok {
  fill: #145a3d;
}

.mole-svg .svg-warn {
  fill: #8a1f1f;
}

.mole-svg .svg-note {
  font-family: var(--verso-text-font-family);
  font-size: 9.8px;
  fill: #4c5f6d;
}

.mole-bytes-wrap {
  margin: 0;
}

table.mole-bytes {
  width: 100%;
  min-width: 34rem;
  border-collapse: collapse;
  font-size: 0.8rem;
  text-align: center;
}

table.mole-bytes th,
table.mole-bytes td {
  border: 1px solid #c6d5de;
  padding: 0.35rem 0.25rem;
}

table.mole-bytes .mole-bytes-lbl {
  text-align: left;
  padding-left: 0.5rem;
  padding-right: 0.6rem;
  font-weight: 600;
  color: #3a4f5e;
  background: #f2f6f8;
  width: 4.5rem;
}

table.mole-bytes .mole-bytes-idx th {
  background: #f2f6f8;
  color: #556877;
  font-weight: 600;
  font-size: 0.72rem;
}

table.mole-bytes .mole-bytes-hex td:not(.mole-bytes-lbl) {
  font-family: var(--verso-code-font-family);
  font-weight: 600;
  background: #ffffff;
}

table.mole-bytes .mole-bytes-hex td.hi {
  background: #fbeaea;
  color: #8a1f1f;
}

table.mole-bytes .mole-bytes-parse td:not(.mole-bytes-lbl) {
  font-size: 0.75rem;
  line-height: 1.3;
}

main table.mole-bytes code:not(.hl) {
  background: transparent;
  border: none;
  padding: 0;
  font-size: 0.92em;
  color: inherit;
}

table.mole-bytes .seg-a { background: #eaf2f7; color: #1b4965; }
table.mole-bytes .seg-b { background: #fcf3e3; color: #7a4b06; }
table.mole-bytes .seg-c { background: #edf5ef; color: #1d573b; }
table.mole-bytes .seg-d { background: #f1eff9; color: #483d75; }
table.mole-bytes .seg-e { background: #eef1f4; color: #2f3d47; }
table.mole-bytes .seg-warn { background: #fbeaea; color: #8a1f1f; font-weight: 600; }

.mole-bytes-sub {
  display: flex;
  flex-direction: column;
  gap: 0.35rem;
  margin-top: 0.7rem;
  font-size: 0.82rem;
  color: #263845;
}

.mole-bytes-tag {
  display: flex;
  align-items: center;
  gap: 0.5rem;
  flex-wrap: wrap;
}

.tag-pill {
  font-family: var(--verso-code-font-family);
  font-size: 0.76rem;
  font-weight: 700;
  padding: 0.1rem 0.45rem;
  border-radius: 0.25rem;
}

.tag-spend { background: #e6f4ee; color: #145a3d; border: 1px solid #b7decb; }
.tag-refund { background: #e8f1f6; color: #1b4965; border: 1px solid #bdd3e0; }
"##

end MoleSpec.Book.Style
