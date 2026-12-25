<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dd ARIA-CHECKED="true">x</dd>
<dd aria-label="a" {...rest}>x</dd>
<dd role={x} aria-sort="none">x</dd>
