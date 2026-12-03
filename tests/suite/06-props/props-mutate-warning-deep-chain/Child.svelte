<script>
	let { object } = $props();
</script>

<button onclick={() => (object.inner.list[0] += 1)}>proxy chain</button>
<button onclick={() => (object.plain.inner.x = 1)}>plain intermediate</button>
