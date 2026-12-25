<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h6 aria-sort={x}>x</h6>
<h6 aria-sort {...rest}>x</h6>
