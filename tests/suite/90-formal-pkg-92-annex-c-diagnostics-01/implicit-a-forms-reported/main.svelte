<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<a aria-sort={x}>x</a>
<a aria-level="1">x</a>
<a aria-sort {...rest}>x</a>
