<script>
	let { x } = $props();
	function f() {}
</script>

<div role="button" disabled={x} onkeydown={f}></div>
<div role="button" aria-disabled={x} onkeydown={f}></div>
