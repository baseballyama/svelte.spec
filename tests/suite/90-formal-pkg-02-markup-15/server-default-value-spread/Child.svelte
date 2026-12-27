<script>
	let { o, v } = $props();
</script>

<input data-a="1"
{...o} data-b="2" /><input
{...o} value={v} />
