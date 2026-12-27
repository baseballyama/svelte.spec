<script>
	let { v, c, o } = $props();
</script>

<input value={v} /><input value="a{v}" title={v} /><input type="checkbox" checked={c} /><input type="checkbox" checked={c} value="box" /><input type="hidden" value={v} /><input
{...o} /><input
{...o} type="radio" checked={c} /><input VALUE="static" type="search" checked={c} />
