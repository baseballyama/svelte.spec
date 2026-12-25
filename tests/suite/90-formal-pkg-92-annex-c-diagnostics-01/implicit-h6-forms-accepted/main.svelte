<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h6 ARIA-CHECKED="true">x</h6>
<h6 aria-level="1">x</h6>
<h6 aria-label="a" {...rest}>x</h6>
<h6 role={x} aria-sort="none">x</h6>
