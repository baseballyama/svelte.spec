<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => { value = 'new'; console.log(value); }}>{value}</button>
