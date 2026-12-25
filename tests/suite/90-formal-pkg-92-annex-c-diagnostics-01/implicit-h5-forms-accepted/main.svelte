<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<h5 ARIA-CHECKED="true">x</h5>
<h5 aria-level="1">x</h5>
<h5 aria-label="a" {...rest}>x</h5>
<h5 role={x} aria-sort="none">x</h5>
