<script>
	export let n;
</script>

{#if n > 0}<i>{#each Array(2) as _}b{/each}c</i><svelte:self n={n - 2} />{/if}c<span><svelte:self n={n - 1} /></span>
