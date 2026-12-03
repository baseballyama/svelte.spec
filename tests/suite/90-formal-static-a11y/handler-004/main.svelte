<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div oncontextmenu={f}>x</div>
<div role="button" oncontextmenu={f}>x</div>
<div role="presentation" oncontextmenu={f}>x</div>
<li oncontextmenu={f}>x</li>
<button oncontextmenu={f}>x</button>
<div aria-hidden="true" oncontextmenu={f}>x</div>
<div oncontextmenu={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} oncontextmenu={f}>x</svelte:element>
