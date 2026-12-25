<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<optgroup aria-sort={x}>x</optgroup>
<optgroup aria-level="1">x</optgroup>
<optgroup aria-sort {...rest}>x</optgroup>
