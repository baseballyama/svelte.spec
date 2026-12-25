<script>
	let { p, promise } = $props();
</script>

<p>content {p} {await promise}</p>
