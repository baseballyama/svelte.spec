<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointerenter={f}>x</div>
<div role="button" onpointerenter={f}>x</div>
<div role="presentation" onpointerenter={f}>x</div>
<li onpointerenter={f}>x</li>
<button onpointerenter={f}>x</button>
<div aria-hidden="true" onpointerenter={f}>x</div>
<div onpointerenter={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointerenter={f}>x</svelte:element>
