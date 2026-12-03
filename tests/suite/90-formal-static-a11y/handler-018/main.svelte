<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmouseout={f}>x</div>
<div role="button" onmouseout={f}>x</div>
<div role="presentation" onmouseout={f}>x</div>
<li onmouseout={f}>x</li>
<button onmouseout={f}>x</button>
<div aria-hidden="true" onmouseout={f}>x</div>
<div onmouseout={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmouseout={f}>x</svelte:element>
