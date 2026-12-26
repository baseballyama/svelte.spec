<script>
	let { v, c } = $props();
</script>

<input value="s" defaultValue={v}>
<textarea defaultValue={v}>text</textarea>
<input type="checkbox" checked defaultChecked={c}>
<input defaultValue="{v}!" value="t">
