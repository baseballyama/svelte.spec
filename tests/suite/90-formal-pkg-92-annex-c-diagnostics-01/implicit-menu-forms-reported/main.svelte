<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<menu aria-sort={x}>x</menu>
<menu aria-level="1">x</menu>
<menu aria-sort {...rest}>x</menu>
