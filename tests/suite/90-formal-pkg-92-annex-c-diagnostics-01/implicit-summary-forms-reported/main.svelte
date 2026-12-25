<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<summary aria-sort={x}>x</summary>
<summary aria-level="1">x</summary>
<summary aria-sort {...rest}>x</summary>
