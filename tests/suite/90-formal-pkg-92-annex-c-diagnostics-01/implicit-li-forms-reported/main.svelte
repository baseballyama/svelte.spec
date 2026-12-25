<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<li aria-sort={x}>x</li>
<li aria-sort {...rest}>x</li>
