<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ondblclick={f}>x</div>
<div role="button" ondblclick={f}>x</div>
<div role="presentation" ondblclick={f}>x</div>
<li ondblclick={f}>x</li>
<button ondblclick={f}>x</button>
<div aria-hidden="true" ondblclick={f}>x</div>
<div ondblclick={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ondblclick={f}>x</svelte:element>
