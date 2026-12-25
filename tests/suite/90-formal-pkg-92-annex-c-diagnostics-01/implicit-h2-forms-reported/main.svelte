<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h2 aria-sort={x}>x</h2>
<h2 aria-sort {...rest}>x</h2>
