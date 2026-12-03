<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerup={f}>x</div>
<div role="button" onpointerup={f}>x</div>
<div role="presentation" onpointerup={f}>x</div>
<li onpointerup={f}>x</li>
<button onpointerup={f}>x</button>
<div aria-hidden="true" onpointerup={f}>x</div>
<div onpointerup={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerup={f}>x</svelte:element>
