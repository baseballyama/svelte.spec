<script>
	let { value = undefined, checked = null } = $props();
</script>

<input {value} defaultValue="fallback" />
<input value={null} defaultValue="fallback" />
<input type="checkbox" {checked} defaultChecked={true} />
<input value="given" defaultValue="fallback" />
