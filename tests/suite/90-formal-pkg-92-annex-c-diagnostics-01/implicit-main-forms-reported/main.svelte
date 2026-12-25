<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<main aria-sort={x}>x</main>
<main aria-level="1">x</main>
<main aria-sort {...rest}>x</main>
