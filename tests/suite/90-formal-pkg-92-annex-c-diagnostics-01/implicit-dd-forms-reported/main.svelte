<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dd aria-sort={x}>x</dd>
<dd aria-level="1">x</dd>
<dd aria-sort {...rest}>x</dd>
