<script>
	let { x = $bindable() } = $props();
</script>

<button onclick={() => (x = 'local')}>{x}</button>
