<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerdown={f}>x</div>
<div role="button" onpointerdown={f}>x</div>
<div role="presentation" onpointerdown={f}>x</div>
<li onpointerdown={f}>x</li>
<button onpointerdown={f}>x</button>
<div aria-hidden="true" onpointerdown={f}>x</div>
<div onpointerdown={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerdown={f}>x</svelte:element>
