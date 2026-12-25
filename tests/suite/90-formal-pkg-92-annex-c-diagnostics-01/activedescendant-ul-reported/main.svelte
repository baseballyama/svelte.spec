<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<ul aria-activedescendant="a">x</ul>
<ul aria-activedescendant={x}>x</ul>
<ul ARIA-ACTIVEDESCENDANT="a">x</ul>
<ul aria-activedescendant="a" TABINDEX="0">x</ul>
<ul aria-activedescendant="a" onclick={f} onkeydown={f}>x</ul>
