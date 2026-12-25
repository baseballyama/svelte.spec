<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<div aria-activedescendant="{x}">x</div>
<div aria-atomic="{x}">x</div>
<div aria-autocomplete="{x}">x</div>
<div aria-braillelabel="{x}">x</div>
<div aria-brailleroledescription="{x}">x</div>
<div aria-busy="{x}">x</div>
<div aria-checked="{x}">x</div>
<div aria-colcount="{x}">x</div>
<div aria-colindex="{x}">x</div>
<div aria-colspan="{x}">x</div>
<div aria-controls="{x}">x</div>
<div aria-current="{x}">x</div>
<div aria-describedby="{x}">x</div>
<div aria-description="{x}">x</div>
<div aria-details="{x}">x</div>
<div aria-disabled="{x}">x</div>
<div aria-dropeffect="{x}">x</div>
<div aria-errormessage="{x}">x</div>
<div aria-expanded="{x}">x</div>
<div aria-flowto="{x}">x</div>
<div aria-grabbed="{x}">x</div>
<div aria-haspopup="{x}">x</div>
<div aria-hidden="{x}">x</div>
<div aria-invalid="{x}">x</div>
<div aria-keyshortcuts="{x}">x</div>
<div aria-label="{x}">x</div>
<div aria-labelledby="{x}">x</div>
<div aria-level="{x}">x</div>
<div aria-live="{x}">x</div>
<div aria-modal="{x}">x</div>
<div aria-multiline="{x}">x</div>
<div aria-multiselectable="{x}">x</div>
<div aria-orientation="{x}">x</div>
<div aria-owns="{x}">x</div>
<div aria-placeholder="{x}">x</div>
<div aria-posinset="{x}">x</div>
<div aria-pressed="{x}">x</div>
<div aria-readonly="{x}">x</div>
<div aria-relevant="{x}">x</div>
<div aria-required="{x}">x</div>
<div aria-roledescription="{x}">x</div>
<div aria-rowcount="{x}">x</div>
<div aria-rowindex="{x}">x</div>
<div aria-rowspan="{x}">x</div>
<div aria-selected="{x}">x</div>
<div aria-setsize="{x}">x</div>
<div aria-sort="{x}">x</div>
<div aria-valuemax="{x}">x</div>
<div aria-valuemin="{x}">x</div>
<div aria-valuenow="{x}">x</div>
<div aria-valuetext="{x}">x</div>
<button title="t" tabindex="{x}">x</button>
<li title="t" tabindex="{x}">x</li>
<svelte:element this={tag} title="t" tabindex="{x}">x</svelte:element>
<div title="t" role="{x}" onclick={f} aria-sort="none">x</div>
<button title="t" role="{x}" onclick={f} aria-sort="none">x</button>
<li title="t" role="{x}" onclick={f} aria-sort="none">x</li>
<svelte:element this={tag} title="t" role="{x}" onclick={f} aria-sort="none">x</svelte:element>
<input type="text" autocomplete="{x}">
<input type="{x}" autocomplete="nope" aria-sort="none">
<a href="{x}">x</a>
<a xlink:href="{x}">x</a>
<a id="{x}">x</a>
<a name="{x}">x</a>
<a aria-disabled="{x}">x</a>
<img alt="{x}">
<img alt="photo" aria-hidden="{x}">
<img src="{x}">
<button aria-hidden="{x}"></button>
<button inert="{x}"></button>
<video src="{x}"><track kind="{x}"></video>
<video src="a" muted="{x}"></video>
<div onclick={f} aria-hidden="{x}">x</div>
<div role="button" onclick={f} onkeydown={f} disabled="{x}">x</div>
<th scope="{x}" role="rowheader">x</th>
