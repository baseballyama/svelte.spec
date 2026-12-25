<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<article ARIA-CHECKED="true">x</article>
<article aria-label="a" {...rest}>x</article>
<article role={x} aria-sort="none">x</article>
