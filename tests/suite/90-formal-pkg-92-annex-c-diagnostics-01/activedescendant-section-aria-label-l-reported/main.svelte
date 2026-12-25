<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<section aria-label="l" aria-activedescendant="a">x</section>
<section aria-label="l" aria-activedescendant={x}>x</section>
<section aria-label="l" ARIA-ACTIVEDESCENDANT="a">x</section>
<section aria-label="l" aria-activedescendant="a" TABINDEX="0">x</section>
<section aria-label="l" aria-activedescendant="a" onclick={f} onkeydown={f}>x</section>
