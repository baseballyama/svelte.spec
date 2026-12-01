<script>
	let { value } = $props();
</script>

<button onclick={() => (value = 'local')}>{value}</button>
