<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ontouchcancel={f}>x</div>
<div role="button" ontouchcancel={f}>x</div>
<div role="presentation" ontouchcancel={f}>x</div>
<li ontouchcancel={f}>x</li>
<button ontouchcancel={f}>x</button>
<div aria-hidden="true" ontouchcancel={f}>x</div>
<div ontouchcancel={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ontouchcancel={f}>x</svelte:element>
