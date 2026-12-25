<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ol ARIA-CHECKED="true">x</ol>
<ol aria-label="a" {...rest}>x</ol>
<ol role={x} aria-sort="none">x</ol>
