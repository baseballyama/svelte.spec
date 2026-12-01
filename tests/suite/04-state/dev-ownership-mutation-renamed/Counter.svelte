<script>
	let { object: renamed } = $props();
</script>

<button onclick={() => (renamed.count += 1)}>{renamed.count}</button>
