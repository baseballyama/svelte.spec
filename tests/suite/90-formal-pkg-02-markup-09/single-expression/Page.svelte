<script>
	let { v } = $props();
</script>

<p hidden={v} data-a={v}></p>
<p hidden="{v}" data-a="{v}"></p>
<input type="checkbox" checked={v} disabled='{v}'>
<input type="checkbox" checked="{v}" disabled={v}>
<p data-a="{v} "></p>
