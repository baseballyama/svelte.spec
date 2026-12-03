<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmouseup={f}>x</div>
<div role="button" onmouseup={f}>x</div>
<div role="presentation" onmouseup={f}>x</div>
<li onmouseup={f}>x</li>
<button onmouseup={f}>x</button>
<div aria-hidden="true" onmouseup={f}>x</div>
<div onmouseup={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmouseup={f}>x</svelte:element>
