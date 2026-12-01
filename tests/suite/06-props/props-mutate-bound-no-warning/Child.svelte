<script>
	let { object = $bindable() } = $props();
</script>

<button onclick={() => object.count++}>{object.count}</button>
