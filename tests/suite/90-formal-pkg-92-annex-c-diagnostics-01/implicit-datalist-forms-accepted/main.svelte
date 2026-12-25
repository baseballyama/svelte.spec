<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<datalist ARIA-CHECKED="true"></datalist>
<datalist aria-label="a" {...rest}></datalist>
<datalist role={x} aria-sort="none"></datalist>
