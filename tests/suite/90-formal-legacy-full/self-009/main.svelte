<script>
	export let n;
</script>

a{#each Array(0) as _}{#if n > 0}{#key n}<svelte:self n={n - 2} />b{/key}{/if}{/each}<span>{#if n > -1}{#if n > 1}c{:else}c{/if}{#key n}a{/key}{:else}{#if n > 0}ab{/if}{/if}b</span>
