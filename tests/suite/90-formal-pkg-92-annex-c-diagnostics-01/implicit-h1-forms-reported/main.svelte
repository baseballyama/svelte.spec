<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h1 aria-sort={x}>x</h1>
<h1 aria-sort {...rest}>x</h1>
