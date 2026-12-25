<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<datalist aria-sort={x}></datalist>
<datalist aria-level="1"></datalist>
<datalist aria-sort {...rest}></datalist>
