<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<tr ARIA-CHECKED="true"></tr>
<tr aria-level="1"></tr>
<tr aria-label="a" {...rest}></tr>
<tr role={x} aria-sort="none"></tr>
