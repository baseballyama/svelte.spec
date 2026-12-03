<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmouseleave={f}>x</div>
<div role="button" onmouseleave={f}>x</div>
<div role="presentation" onmouseleave={f}>x</div>
<li onmouseleave={f}>x</li>
<button onmouseleave={f}>x</button>
<div aria-hidden="true" onmouseleave={f}>x</div>
<div onmouseleave={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmouseleave={f}>x</svelte:element>
