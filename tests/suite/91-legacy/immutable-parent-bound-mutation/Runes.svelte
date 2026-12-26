<script>
	let { p = $bindable() } = $props();
</script>

<button onclick={() => (p.n += 1)}>runes</button>
