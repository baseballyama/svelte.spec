<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onmouseover={f}>x</div>
<div role="button" onmouseover={f}>x</div>
<div role="presentation" onmouseover={f}>x</div>
<li onmouseover={f}>x</li>
<button onmouseover={f}>x</button>
<div aria-hidden="true" onmouseover={f}>x</div>
<div onmouseover={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onmouseover={f}>x</svelte:element>
