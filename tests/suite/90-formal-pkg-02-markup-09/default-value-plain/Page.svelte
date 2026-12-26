<script>
	let { v, c } = $props();
</script>

<input defaultValue={v}>
<textarea defaultValue={v}></textarea>
<input type="number" defaultValue="{v}">
<input type="checkbox" defaultChecked={c}>
<input defaultValue="x{v}">
