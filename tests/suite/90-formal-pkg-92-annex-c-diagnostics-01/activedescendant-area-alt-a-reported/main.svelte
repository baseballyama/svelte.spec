<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<area alt="a" aria-activedescendant="a">
<area alt="a" aria-activedescendant={x}>
<area alt="a" ARIA-ACTIVEDESCENDANT="a">
<area alt="a" aria-activedescendant="a" TABINDEX="0">
<area alt="a" aria-activedescendant="a" onclick={f} onkeydown={f}>
