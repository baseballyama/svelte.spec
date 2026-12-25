<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dialog aria-sort={x}>x</dialog>
<dialog aria-level="1">x</dialog>
<dialog aria-sort {...rest}>x</dialog>
