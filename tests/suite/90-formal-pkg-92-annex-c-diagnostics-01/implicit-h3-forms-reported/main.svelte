<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h3 aria-sort={x}>x</h3>
<h3 aria-sort {...rest}>x</h3>
