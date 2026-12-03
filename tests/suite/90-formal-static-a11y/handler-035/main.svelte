<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onfocusin={f}>x</div>
<div role="button" onfocusin={f}>x</div>
<div role="presentation" onfocusin={f}>x</div>
<li onfocusin={f}>x</li>
<button onfocusin={f}>x</button>
<div aria-hidden="true" onfocusin={f}>x</div>
<div onfocusin={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onfocusin={f}>x</svelte:element>
