<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<nav aria-sort={x}>x</nav>
<nav aria-level="1">x</nav>
<nav aria-sort {...rest}>x</nav>
