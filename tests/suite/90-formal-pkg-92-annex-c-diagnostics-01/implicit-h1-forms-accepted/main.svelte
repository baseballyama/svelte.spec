<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h1 ARIA-CHECKED="true">x</h1>
<h1 aria-level="1">x</h1>
<h1 aria-label="a" {...rest}>x</h1>
<h1 role={x} aria-sort="none">x</h1>
