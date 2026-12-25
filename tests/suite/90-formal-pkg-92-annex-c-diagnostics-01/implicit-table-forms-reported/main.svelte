<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<table aria-sort={x}></table>
<table aria-level="1"></table>
<table aria-sort {...rest}></table>
