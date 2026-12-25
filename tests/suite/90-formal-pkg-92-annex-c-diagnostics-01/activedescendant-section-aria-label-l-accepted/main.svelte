<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<section aria-label="l" aria-activedescendant="a" tabindex="0">x</section>
<section aria-label="l" aria-activedescendant="a" tabindex={x}>x</section>
<section aria-label="l" aria-activedescendant="a" {...rest}>x</section>
