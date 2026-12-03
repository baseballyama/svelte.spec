<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointermove={f}>x</div>
<div role="button" onpointermove={f}>x</div>
<div role="presentation" onpointermove={f}>x</div>
<li onpointermove={f}>x</li>
<button onpointermove={f}>x</button>
<div aria-hidden="true" onpointermove={f}>x</div>
<div onpointermove={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointermove={f}>x</svelte:element>
