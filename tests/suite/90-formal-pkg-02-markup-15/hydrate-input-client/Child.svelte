<script>
	let { v, c, o } = $props();
</script>

<input value={v} /><input type="checkbox" checked={c} /><textarea value={v}></textarea><input
{...o} />
