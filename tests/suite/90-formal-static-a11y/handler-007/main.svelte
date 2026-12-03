<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragend={f}>x</div>
<div role="button" ondragend={f}>x</div>
<div role="presentation" ondragend={f}>x</div>
<li ondragend={f}>x</li>
<button ondragend={f}>x</button>
<div aria-hidden="true" ondragend={f}>x</div>
<div ondragend={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragend={f}>x</svelte:element>
