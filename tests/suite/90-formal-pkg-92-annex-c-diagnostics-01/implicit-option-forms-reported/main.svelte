<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<option aria-sort={x}>x</option>
<option aria-level="1">x</option>
<option aria-sort {...rest}>x</option>
