<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h2 ARIA-CHECKED="true">x</h2>
<h2 aria-level="1">x</h2>
<h2 aria-label="a" {...rest}>x</h2>
<h2 role={x} aria-sort="none">x</h2>
