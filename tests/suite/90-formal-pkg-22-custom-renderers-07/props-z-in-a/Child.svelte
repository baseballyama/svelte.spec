<svelte:options customRenderer="./z.js" />
<script>
	let { t, b, l, children } = $props();
</script>
{t}{#if b}<b>{t}</b>{:else}no{/if}<p>{@render children()}</p>{#each l as k (k)}<k>{k}</k>{/each}
