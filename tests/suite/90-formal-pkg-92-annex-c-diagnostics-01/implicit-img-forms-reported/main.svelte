<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<img aria-sort={x}>
<img aria-level="1">
<img aria-sort {...rest}>
