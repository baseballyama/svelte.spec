<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<section ARIA-CHECKED="true">x</section>
<section aria-label="a" {...rest}>x</section>
<section role={x} aria-sort="none">x</section>
