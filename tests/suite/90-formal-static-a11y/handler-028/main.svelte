<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onpointercancel={f}>x</div>
<div role="button" onpointercancel={f}>x</div>
<div role="presentation" onpointercancel={f}>x</div>
<li onpointercancel={f}>x</li>
<button onpointercancel={f}>x</button>
<div aria-hidden="true" onpointercancel={f}>x</div>
<div onpointercancel={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onpointercancel={f}>x</svelte:element>
