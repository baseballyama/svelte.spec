<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h4 aria-sort={x}>x</h4>
<h4 aria-sort {...rest}>x</h4>
