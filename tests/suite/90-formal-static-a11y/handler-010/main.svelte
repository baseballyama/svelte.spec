<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondragleave={f}>x</div>
<div role="button" ondragleave={f}>x</div>
<div role="presentation" ondragleave={f}>x</div>
<li ondragleave={f}>x</li>
<button ondragleave={f}>x</button>
<div aria-hidden="true" ondragleave={f}>x</div>
<div ondragleave={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondragleave={f}>x</svelte:element>
