<script>
	let { object = $bindable() } = $props();
</script>

<button onclick={() => (object = { count: 10 })}>assign</button>
<button onclick={() => object.count++}>mutate</button>
<p>{object?.count}</p>
