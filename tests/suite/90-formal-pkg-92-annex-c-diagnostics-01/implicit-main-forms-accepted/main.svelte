<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<main ARIA-CHECKED="true">x</main>
<main aria-label="a" {...rest}>x</main>
<main role={x} aria-sort="none">x</main>
