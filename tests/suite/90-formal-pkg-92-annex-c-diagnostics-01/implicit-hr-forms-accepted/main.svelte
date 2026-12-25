<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<hr ARIA-CHECKED="true">
<hr aria-label="a" {...rest}>
<hr role={x} aria-sort="none">
