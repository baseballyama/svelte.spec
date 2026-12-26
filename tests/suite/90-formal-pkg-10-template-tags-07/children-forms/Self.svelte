<script>
	let { n = 1, a = 'a of Self', children, row } = $props();
</script>{#if n > 0}<svelte:self n={n - 1}><b>{n}</b> {a}</svelte:self>{:else}{n}:{@render children()}{/if}