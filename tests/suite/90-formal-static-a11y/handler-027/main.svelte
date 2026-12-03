<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerout={f}>x</div>
<div role="button" onpointerout={f}>x</div>
<div role="presentation" onpointerout={f}>x</div>
<li onpointerout={f}>x</li>
<button onpointerout={f}>x</button>
<div aria-hidden="true" onpointerout={f}>x</div>
<div onpointerout={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerout={f}>x</svelte:element>
