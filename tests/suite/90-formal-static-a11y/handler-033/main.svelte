<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onfocus={f}>x</div>
<div role="button" onfocus={f}>x</div>
<div role="presentation" onfocus={f}>x</div>
<li onfocus={f}>x</li>
<button onfocus={f}>x</button>
<div aria-hidden="true" onfocus={f}>x</div>
<svelte:element this={tag} onfocus={f}>x</svelte:element>
