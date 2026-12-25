<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<tfoot aria-sort={x}></tfoot>
<tfoot aria-level="1"></tfoot>
<tfoot aria-sort {...rest}></tfoot>
