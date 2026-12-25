<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<output aria-sort={x}>x</output>
<output aria-level="1">x</output>
<output aria-sort {...rest}>x</output>
