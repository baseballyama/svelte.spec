<script>
	let { value } = $props();
</script>

<button onclick={() => (value = value + '!')}>{value}</button>
