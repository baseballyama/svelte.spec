<script>
	let { object } = $props();
</script>

<button onclick={() => object.count++}>{object.count}</button>
