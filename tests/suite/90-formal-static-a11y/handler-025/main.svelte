<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerleave={f}>x</div>
<div role="button" onpointerleave={f}>x</div>
<div role="presentation" onpointerleave={f}>x</div>
<li onpointerleave={f}>x</li>
<button onpointerleave={f}>x</button>
<div aria-hidden="true" onpointerleave={f}>x</div>
<div onpointerleave={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerleave={f}>x</svelte:element>
