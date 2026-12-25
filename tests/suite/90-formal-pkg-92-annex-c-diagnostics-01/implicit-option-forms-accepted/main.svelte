<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<option ARIA-CHECKED="true">x</option>
<option aria-label="a" {...rest}>x</option>
<option role={x} aria-sort="none">x</option>
