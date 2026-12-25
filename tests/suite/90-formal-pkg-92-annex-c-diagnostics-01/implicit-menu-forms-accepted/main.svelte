<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<menu ARIA-CHECKED="true">x</menu>
<menu aria-label="a" {...rest}>x</menu>
<menu role={x} aria-sort="none">x</menu>
