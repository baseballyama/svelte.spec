<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<area alt="a" href={x} aria-activedescendant="a">
<area alt="a" href={x} aria-activedescendant={x}>
<area alt="a" href={x} ARIA-ACTIVEDESCENDANT="a">
<area alt="a" href={x} aria-activedescendant="a" tabindex="0">
<area alt="a" href={x} aria-activedescendant="a" tabindex={x}>
<area alt="a" href={x} aria-activedescendant="a" TABINDEX="0">
<area alt="a" href={x} aria-activedescendant="a" {...rest}>
<area alt="a" href={x} aria-activedescendant="a" onclick={f} onkeydown={f}>
