<script>
	let { n, children } = $props();
</script>{@render children()}|{@render children()}|{#each n as i}<p>{i}:{@render children()}</p>{/each}{#if n.length}<div>{@render children()}</div>{/if}