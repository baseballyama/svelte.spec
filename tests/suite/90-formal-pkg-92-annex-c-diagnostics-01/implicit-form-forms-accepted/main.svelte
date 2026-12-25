<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<form ARIA-CHECKED="true">x</form>
<form aria-label="a" {...rest}>x</form>
<form role={x} aria-sort="none">x</form>
