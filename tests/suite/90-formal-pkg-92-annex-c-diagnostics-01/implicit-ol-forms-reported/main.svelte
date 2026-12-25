<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ol aria-sort={x}>x</ol>
<ol aria-level="1">x</ol>
<ol aria-sort {...rest}>x</ol>
