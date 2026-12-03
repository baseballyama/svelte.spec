<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ontouchend={f}>x</div>
<div role="button" ontouchend={f}>x</div>
<div role="presentation" ontouchend={f}>x</div>
<li ontouchend={f}>x</li>
<button ontouchend={f}>x</button>
<div aria-hidden="true" ontouchend={f}>x</div>
<div ontouchend={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ontouchend={f}>x</svelte:element>
