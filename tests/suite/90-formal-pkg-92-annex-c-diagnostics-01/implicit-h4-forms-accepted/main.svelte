<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h4 ARIA-CHECKED="true">x</h4>
<h4 aria-level="1">x</h4>
<h4 aria-label="a" {...rest}>x</h4>
<h4 role={x} aria-sort="none">x</h4>
