<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<nav ARIA-CHECKED="true">x</nav>
<nav aria-label="a" {...rest}>x</nav>
<nav role={x} aria-sort="none">x</nav>
