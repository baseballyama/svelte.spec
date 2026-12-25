<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<progress aria-sort={x}>x</progress>
<progress aria-level="1">x</progress>
<progress aria-sort {...rest}>x</progress>
