<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onblur={f}>x</div>
<div role="button" onblur={f}>x</div>
<div role="presentation" onblur={f}>x</div>
<li onblur={f}>x</li>
<button onblur={f}>x</button>
<div aria-hidden="true" onblur={f}>x</div>
<svelte:element this={tag} onblur={f}>x</svelte:element>
