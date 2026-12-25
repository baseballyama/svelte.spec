<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<input aria-activedescendant="a">
<input aria-activedescendant={x}>
<input ARIA-ACTIVEDESCENDANT="a">
<input aria-activedescendant="a" tabindex="0">
<input aria-activedescendant="a" tabindex={x}>
<input aria-activedescendant="a" TABINDEX="0">
<input aria-activedescendant="a" {...rest}>
<input aria-activedescendant="a" onclick={f} onkeydown={f}>
