<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dfn aria-sort={x}>x</dfn>
<dfn aria-level="1">x</dfn>
<dfn aria-sort {...rest}>x</dfn>
