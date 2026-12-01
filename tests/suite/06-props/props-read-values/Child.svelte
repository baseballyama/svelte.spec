<script>
	let { a, b: renamed, 'data-c': c, 1: one } = $props();
</script>

<p>{a} {renamed} {c} {one}</p>
