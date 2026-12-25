<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<li ARIA-CHECKED="true">x</li>
<li aria-level="1">x</li>
<li aria-label="a" {...rest}>x</li>
<li role={x} aria-sort="none">x</li>
