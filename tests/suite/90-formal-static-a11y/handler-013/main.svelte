<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondrop={f}>x</div>
<div role="button" ondrop={f}>x</div>
<div role="presentation" ondrop={f}>x</div>
<li ondrop={f}>x</li>
<button ondrop={f}>x</button>
<div aria-hidden="true" ondrop={f}>x</div>
<div ondrop={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondrop={f}>x</svelte:element>
