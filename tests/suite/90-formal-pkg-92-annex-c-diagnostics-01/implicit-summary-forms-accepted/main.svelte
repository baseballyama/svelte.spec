<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<summary ARIA-CHECKED="true">x</summary>
<summary aria-label="a" {...rest}>x</summary>
<summary role={x} aria-sort="none">x</summary>
