<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onkeydown={f}>x</div>
<div role="button" onkeydown={f}>x</div>
<div role="presentation" onkeydown={f}>x</div>
<li onkeydown={f}>x</li>
<button onkeydown={f}>x</button>
<div aria-hidden="true" onkeydown={f}>x</div>
<div onkeydown={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onkeydown={f}>x</svelte:element>
