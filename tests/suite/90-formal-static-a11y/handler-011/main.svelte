<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragover={f}>x</div>
<div role="button" ondragover={f}>x</div>
<div role="presentation" ondragover={f}>x</div>
<li ondragover={f}>x</li>
<button ondragover={f}>x</button>
<div aria-hidden="true" ondragover={f}>x</div>
<div ondragover={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragover={f}>x</svelte:element>
