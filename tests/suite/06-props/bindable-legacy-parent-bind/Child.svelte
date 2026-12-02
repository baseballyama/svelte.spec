<svelte:options runes />

<script>
	let { value = $bindable() } = $props();
</script>

<button onclick={() => (value = 'child')}>{value}</button>
