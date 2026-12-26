<script>
	let { n = 1, a = 'a of Self', children, row } = $props();
</script>{#if n > 0}<svelte:self n={n - 1}> <!-- c --> {#snippet row()}r{/snippet}<p slot="s">p</p></svelte:self>{:else}{children === undefined ? 'none' : 'passed'}{/if}