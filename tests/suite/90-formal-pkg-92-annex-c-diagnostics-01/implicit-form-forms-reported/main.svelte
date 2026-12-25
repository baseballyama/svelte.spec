<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<form aria-sort={x}>x</form>
<form aria-level="1">x</form>
<form aria-sort {...rest}>x</form>
