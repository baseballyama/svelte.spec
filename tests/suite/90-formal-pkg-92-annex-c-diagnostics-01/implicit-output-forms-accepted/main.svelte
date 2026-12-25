<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<output ARIA-CHECKED="true">x</output>
<output aria-label="a" {...rest}>x</output>
<output role={x} aria-sort="none">x</output>
