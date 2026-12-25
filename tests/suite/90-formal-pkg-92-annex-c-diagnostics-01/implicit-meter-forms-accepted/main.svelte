<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<meter ARIA-CHECKED="true">x</meter>
<meter aria-label="a" {...rest}>x</meter>
<meter role={x} aria-sort="none">x</meter>
