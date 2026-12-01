<script>
	let { form = $bindable() } = $props();
</script>

<button onclick={() => form.count++}>inc</button>
