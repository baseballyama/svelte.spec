<script>
	const counter = $state({ count: 0 });
</script>

<button onclick={() => counter.count++}>{counter.count}</button>
