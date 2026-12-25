<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<a aria-activedescendant="a">x</a>
<a aria-activedescendant={x}>x</a>
<a ARIA-ACTIVEDESCENDANT="a">x</a>
<a aria-activedescendant="a" TABINDEX="0">x</a>
<a aria-activedescendant="a" onclick={f} onkeydown={f}>x</a>
