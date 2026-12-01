<script>
	let { ...rest } = $props();
</script>

<button onclick={() => (rest = { x: 'new' })}>{rest.x}</button>
