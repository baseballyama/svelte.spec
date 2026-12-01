<script>
	let { object } = $props();
</script>

<button onclick={() => (object.count += 1)}>{object.count}</button>
