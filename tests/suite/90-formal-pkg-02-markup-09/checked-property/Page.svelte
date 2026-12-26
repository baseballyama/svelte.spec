<script>
	let { v } = $props();
</script>

<input type="checkbox" checked={v}>
<input type="radio" name="r" checked={v}>
<input type="checkbox" checked>
<input type="checkbox" checked="x{v}">
