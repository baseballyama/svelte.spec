<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<meter aria-sort={x}>x</meter>
<meter aria-level="1">x</meter>
<meter aria-sort {...rest}>x</meter>
