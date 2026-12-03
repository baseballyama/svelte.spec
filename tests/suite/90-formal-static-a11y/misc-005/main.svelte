<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div role="button" onclick={f} aria-hidden="true">x</div>
<div role="button" onclick={f} aria-hidden={x}>x</div>
<div role="button" onclick={f} aria-hidden>x</div>
<div role="button" onclick={f} disabled>x</div>
<div role="button" onclick={f} disabled="">x</div>
<div role="button" onclick={f} disabled="false">x</div>
<div role="button" onclick={f} disabled={x}>x</div>
<div role="button" onclick={f} aria-disabled="TRUE">x</div>
<div role="button" onclick={f} {...x}>x</div>
<input type="hidden" onclick={f} role="presentation">
