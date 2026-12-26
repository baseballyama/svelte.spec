<script>
	let { n = 1, a = 'a of Self', children, row } = $props();
</script>{#if n > 0}<svelte:self n={n - 1}><!-- c --></svelte:self>{:else}{children === undefined ? 'none' : 'passed'}{/if}