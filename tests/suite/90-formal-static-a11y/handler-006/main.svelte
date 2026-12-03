<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondrag={f}>x</div>
<div role="button" ondrag={f}>x</div>
<div role="presentation" ondrag={f}>x</div>
<li ondrag={f}>x</li>
<button ondrag={f}>x</button>
<div aria-hidden="true" ondrag={f}>x</div>
<div ondrag={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondrag={f}>x</svelte:element>
