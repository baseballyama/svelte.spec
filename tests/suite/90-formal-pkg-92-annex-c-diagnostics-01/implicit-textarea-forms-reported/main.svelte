<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<textarea aria-sort={x}>x</textarea>
<textarea aria-level="1">x</textarea>
<textarea aria-sort {...rest}>x</textarea>
