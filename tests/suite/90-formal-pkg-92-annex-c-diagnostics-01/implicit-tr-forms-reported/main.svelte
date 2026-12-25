<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<tr aria-sort={x}></tr>
<tr aria-sort {...rest}></tr>
