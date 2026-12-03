<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ontouchstart={f}>x</div>
<div role="button" ontouchstart={f}>x</div>
<div role="presentation" ontouchstart={f}>x</div>
<li ontouchstart={f}>x</li>
<button ontouchstart={f}>x</button>
<div aria-hidden="true" ontouchstart={f}>x</div>
<div ontouchstart={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ontouchstart={f}>x</svelte:element>
