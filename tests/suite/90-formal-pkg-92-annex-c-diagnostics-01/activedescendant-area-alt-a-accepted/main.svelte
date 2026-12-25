<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<area alt="a" aria-activedescendant="a" tabindex="0">
<area alt="a" aria-activedescendant="a" tabindex={x}>
<area alt="a" aria-activedescendant="a" {...rest}>
