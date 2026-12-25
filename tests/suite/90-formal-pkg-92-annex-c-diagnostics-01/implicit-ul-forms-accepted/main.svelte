<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ul ARIA-CHECKED="true">x</ul>
<ul aria-label="a" {...rest}>x</ul>
<ul role={x} aria-sort="none">x</ul>
