<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onclick={f}>x</div>
<div role="button" onclick={f}>x</div>
<div role="presentation" onclick={f}>x</div>
<li onclick={f}>x</li>
<button onclick={f}>x</button>
<div aria-hidden="true" onclick={f}>x</div>
<div onclick={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onclick={f}>x</svelte:element>
