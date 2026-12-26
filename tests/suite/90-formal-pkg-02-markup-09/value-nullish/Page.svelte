<script>
	let { v } = $props();
</script>

<input value={v} defaultValue="d">
<input defaultValue="d" value={v}>
<input type="number" value={v}>
<progress value={v} max="9"></progress>
