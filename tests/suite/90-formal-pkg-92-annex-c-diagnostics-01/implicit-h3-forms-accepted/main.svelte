<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h3 ARIA-CHECKED="true">x</h3>
<h3 aria-level="1">x</h3>
<h3 aria-label="a" {...rest}>x</h3>
<h3 role={x} aria-sort="none">x</h3>
