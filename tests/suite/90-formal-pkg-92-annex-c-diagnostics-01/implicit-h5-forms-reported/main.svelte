<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h5 aria-sort={x}>x</h5>
<h5 aria-sort {...rest}>x</h5>
