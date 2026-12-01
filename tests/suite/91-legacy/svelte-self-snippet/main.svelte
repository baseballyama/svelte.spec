<script>
	export let n = 0;
</script>

{#snippet more()}<svelte:self n={n + 1} />{/snippet}
<b>{n}</b>
{#if n === 0}{@render more()}{/if}
