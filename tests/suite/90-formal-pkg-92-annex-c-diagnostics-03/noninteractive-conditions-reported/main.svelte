<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<li onmousedown={f}>x</li>
<li onmousedown={f} aria-hidden="false">x</li>
<li onmousedown={f} aria-hidden="">x</li>
<li onmousedown={f} hidden>x</li>
<li onmousedown={f} disabled>x</li>
<li onmousedown={f} aria-disabled="true">x</li>
<div onmousedown={f} role="article">x</div>
<li onmousedown={f} role="article">x</li>
<svelte:element this={tag} onmousedown={f} role="article">x</svelte:element>
<li onmousedown={f} tabindex="0">x</li>
<li onmousedown={f} {@attach f}>x</li>
