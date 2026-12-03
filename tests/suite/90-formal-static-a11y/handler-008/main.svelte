<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragenter={f}>x</div>
<div role="button" ondragenter={f}>x</div>
<div role="presentation" ondragenter={f}>x</div>
<li ondragenter={f}>x</li>
<button ondragenter={f}>x</button>
<div aria-hidden="true" ondragenter={f}>x</div>
<div ondragenter={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragenter={f}>x</svelte:element>
