<script>
	let { ...rest } = $props();
</script>

<button onclick={() => (rest.object.count += 1)}>{rest.object.count}</button>
