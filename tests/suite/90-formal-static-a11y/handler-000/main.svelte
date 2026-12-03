<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onkeypress={f}>x</div>
<div role="button" onkeypress={f}>x</div>
<div role="presentation" onkeypress={f}>x</div>
<li onkeypress={f}>x</li>
<button onkeypress={f}>x</button>
<div aria-hidden="true" onkeypress={f}>x</div>
<div onkeypress={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onkeypress={f}>x</svelte:element>
