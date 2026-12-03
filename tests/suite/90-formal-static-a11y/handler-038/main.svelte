<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onClick={f}>x</div>
<div role="button" onClick={f}>x</div>
<div role="presentation" onClick={f}>x</div>
<li onClick={f}>x</li>
<button onClick={f}>x</button>
<div aria-hidden="true" onClick={f}>x</div>
<div onClick={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onClick={f}>x</svelte:element>
