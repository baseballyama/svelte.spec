<script>
	let { v, w } = $props();
</script>

<input disabled={v} required={w} readonly={v}><button disabled={w}>b</button>
<div disabled={v}></div>
<input type="checkbox" indeterminate={w}>
