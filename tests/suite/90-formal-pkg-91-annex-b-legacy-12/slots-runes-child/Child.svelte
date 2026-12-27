<svelte:options runes={true} />

<script>
	let n = $state(0);
</script>

<p>{$$slots.default}|{$$slots.children}|{$$slots.item}|{#if $$slots.other}other{:else}no{/if}</p>
