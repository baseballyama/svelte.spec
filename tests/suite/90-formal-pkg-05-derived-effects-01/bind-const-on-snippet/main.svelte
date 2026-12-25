<script>
	const d = $derived(null);
</script>

{#snippet s()}<input bind:value={d} />{/snippet}{@render s()}
