<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmousemove={f}>x</div>
<div role="button" onmousemove={f}>x</div>
<div role="presentation" onmousemove={f}>x</div>
<li onmousemove={f}>x</li>
<button onmousemove={f}>x</button>
<div aria-hidden="true" onmousemove={f}>x</div>
<div onmousemove={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmousemove={f}>x</svelte:element>
