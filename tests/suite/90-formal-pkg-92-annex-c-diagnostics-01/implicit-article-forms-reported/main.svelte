<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<article aria-sort={x}>x</article>
<article aria-level="1">x</article>
<article aria-sort {...rest}>x</article>
