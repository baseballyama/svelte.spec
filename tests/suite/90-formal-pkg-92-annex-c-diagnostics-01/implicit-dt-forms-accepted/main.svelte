<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dt ARIA-CHECKED="true">x</dt>
<dt aria-label="a" {...rest}>x</dt>
<dt role={x} aria-sort="none">x</dt>
