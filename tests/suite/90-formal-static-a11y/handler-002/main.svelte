<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onkeyup={f}>x</div>
<div role="button" onkeyup={f}>x</div>
<div role="presentation" onkeyup={f}>x</div>
<li onkeyup={f}>x</li>
<button onkeyup={f}>x</button>
<div aria-hidden="true" onkeyup={f}>x</div>
<div onkeyup={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onkeyup={f}>x</svelte:element>
