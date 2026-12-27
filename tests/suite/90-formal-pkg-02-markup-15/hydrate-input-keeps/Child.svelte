<script>
	let { v, w, c, o } = $props();
</script>

<input value="s" title={v} /><input defaultValue={v} /><input defaultValue={v} value={w} /><input type="checkbox" defaultChecked={c} checked={c} /><input
{...o} value={w} /><input data-value={v} value="s" />
