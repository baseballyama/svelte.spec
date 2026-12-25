<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dialog ARIA-CHECKED="true">x</dialog>
<dialog aria-label="a" {...rest}>x</dialog>
<dialog role={x} aria-sort="none">x</dialog>
