<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<optgroup ARIA-CHECKED="true">x</optgroup>
<optgroup aria-label="a" {...rest}>x</optgroup>
<optgroup role={x} aria-sort="none">x</optgroup>
