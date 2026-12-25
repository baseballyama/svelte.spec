<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<aside aria-sort={x}>x</aside>
<aside aria-level="1">x</aside>
<aside aria-sort {...rest}>x</aside>
