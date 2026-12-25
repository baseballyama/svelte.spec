<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<dt aria-sort={x}>x</dt>
<dt aria-level="1">x</dt>
<dt aria-sort {...rest}>x</dt>
