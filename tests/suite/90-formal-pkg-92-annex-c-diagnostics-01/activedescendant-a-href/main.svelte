<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<a href="/" aria-activedescendant="a">x</a>
<a href="/" aria-activedescendant={x}>x</a>
<a href="/" ARIA-ACTIVEDESCENDANT="a">x</a>
<a href="/" aria-activedescendant="a" tabindex="0">x</a>
<a href="/" aria-activedescendant="a" tabindex={x}>x</a>
<a href="/" aria-activedescendant="a" TABINDEX="0">x</a>
<a href="/" aria-activedescendant="a" {...rest}>x</a>
<a href="/" aria-activedescendant="a" onclick={f} onkeydown={f}>x</a>
