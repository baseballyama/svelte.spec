<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<fieldset aria-sort={x}>x</fieldset>
<fieldset aria-level="1">x</fieldset>
<fieldset aria-sort {...rest}>x</fieldset>
