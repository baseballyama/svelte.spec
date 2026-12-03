<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div oninput={f}>x</div>
<div role="button" oninput={f}>x</div>
<div role="presentation" oninput={f}>x</div>
<li oninput={f}>x</li>
<button oninput={f}>x</button>
<div aria-hidden="true" oninput={f}>x</div>
<div oninput={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} oninput={f}>x</svelte:element>
