<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerover={f}>x</div>
<div role="button" onpointerover={f}>x</div>
<div role="presentation" onpointerover={f}>x</div>
<li onpointerover={f}>x</li>
<button onpointerover={f}>x</button>
<div aria-hidden="true" onpointerover={f}>x</div>
<div onpointerover={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerover={f}>x</svelte:element>
