<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<section aria-sort={x}>x</section>
<section aria-level="1">x</section>
<section aria-sort {...rest}>x</section>
