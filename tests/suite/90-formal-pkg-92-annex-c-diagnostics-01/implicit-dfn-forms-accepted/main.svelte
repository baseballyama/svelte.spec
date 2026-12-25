<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dfn ARIA-CHECKED="true">x</dfn>
<dfn aria-label="a" {...rest}>x</dfn>
<dfn role={x} aria-sort="none">x</dfn>
