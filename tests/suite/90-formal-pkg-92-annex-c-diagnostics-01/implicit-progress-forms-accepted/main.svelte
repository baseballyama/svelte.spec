<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<progress ARIA-CHECKED="true">x</progress>
<progress aria-label="a" {...rest}>x</progress>
<progress role={x} aria-sort="none">x</progress>
