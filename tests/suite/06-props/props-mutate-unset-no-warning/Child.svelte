<script>
	let { object = $bindable({ count: 0 }) } = $props();
</script>

<button onclick={() => object.count++}>{object.count}</button>
