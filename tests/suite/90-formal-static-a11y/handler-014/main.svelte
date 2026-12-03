<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmousedown={f}>x</div>
<div role="button" onmousedown={f}>x</div>
<div role="presentation" onmousedown={f}>x</div>
<li onmousedown={f}>x</li>
<button onmousedown={f}>x</button>
<div aria-hidden="true" onmousedown={f}>x</div>
<div onmousedown={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmousedown={f}>x</svelte:element>
