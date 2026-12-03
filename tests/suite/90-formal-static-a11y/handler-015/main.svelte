<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmouseenter={f}>x</div>
<div role="button" onmouseenter={f}>x</div>
<div role="presentation" onmouseenter={f}>x</div>
<li onmouseenter={f}>x</li>
<button onmouseenter={f}>x</button>
<div aria-hidden="true" onmouseenter={f}>x</div>
<div onmouseenter={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmouseenter={f}>x</svelte:element>
