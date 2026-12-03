<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragstart={f}>x</div>
<div role="button" ondragstart={f}>x</div>
<div role="presentation" ondragstart={f}>x</div>
<li ondragstart={f}>x</li>
<button ondragstart={f}>x</button>
<div aria-hidden="true" ondragstart={f}>x</div>
<div ondragstart={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragstart={f}>x</svelte:element>
