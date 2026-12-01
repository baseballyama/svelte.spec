<script>
	let { value } = $props();
</script>

<button onclick={() => (value = 'child')}>{value}</button>
