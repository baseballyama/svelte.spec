<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onfocusout={f}>x</div>
<div role="button" onfocusout={f}>x</div>
<div role="presentation" onfocusout={f}>x</div>
<li onfocusout={f}>x</li>
<button onfocusout={f}>x</button>
<div aria-hidden="true" onfocusout={f}>x</div>
<div onfocusout={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onfocusout={f}>x</svelte:element>
