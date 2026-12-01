<script>
	let { object } = $props();
</script>

<button onclick={() => (object.plain.x = 1)}>mutate</button>
