<svelte:options runes={false} />

<script>
	export let children = undefined;
</script>

<p><slot v="v">none</slot>|{#if children}children{/if}|{$$slots.default}</p>
