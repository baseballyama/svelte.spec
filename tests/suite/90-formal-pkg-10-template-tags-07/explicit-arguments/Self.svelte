<script>
	let { n = 1, a = 'a of Self', children, row } = $props();
</script>{#if n > 0}<svelte:self n={n - 1}> {#snippet children(i)}{i}{n}{a}{/snippet} </svelte:self>{:else}{@render children('i')}{/if}