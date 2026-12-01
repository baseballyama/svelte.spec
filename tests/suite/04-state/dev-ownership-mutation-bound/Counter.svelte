<script>
	let { object = $bindable(), box } = $props();
</script>

<button onclick={() => (object.count += 1)}>{object.count}</button>
<button onclick={() => (box.count += 1)}>{box.count}</button>
