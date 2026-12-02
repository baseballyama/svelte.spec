<svelte:options runes />

<script>
	let { count, label = 'none' } = $props();
	let doubled = $derived(count * 2);
</script>

<p>{label} {count} {doubled}</p>
