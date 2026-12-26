<script>
	let { v, w } = $props();
</script>

<progress value={v} max="5"></progress>
<progress value="{v}"></progress>
<progress {...{ value: v }}></progress>
<meter value={w}></meter>
