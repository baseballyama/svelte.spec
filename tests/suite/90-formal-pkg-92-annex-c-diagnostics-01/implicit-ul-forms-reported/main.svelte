<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ul aria-sort={x}>x</ul>
<ul aria-level="1">x</ul>
<ul aria-sort {...rest}>x</ul>
