<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<fieldset ARIA-CHECKED="true">x</fieldset>
<fieldset aria-label="a" {...rest}>x</fieldset>
<fieldset role={x} aria-sort="none">x</fieldset>
