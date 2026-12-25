<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<textarea ARIA-CHECKED="true">x</textarea>
<textarea aria-label="a" {...rest}>x</textarea>
<textarea role={x} aria-sort="none">x</textarea>
