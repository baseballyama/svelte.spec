<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragexit={f}>x</div>
<div role="button" ondragexit={f}>x</div>
<div role="presentation" ondragexit={f}>x</div>
<li ondragexit={f}>x</li>
<button ondragexit={f}>x</button>
<div aria-hidden="true" ondragexit={f}>x</div>
<div ondragexit={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragexit={f}>x</svelte:element>
