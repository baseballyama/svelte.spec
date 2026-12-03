<script>
	export let n;
</script>

{n}{n}<b>{#if n > 0}a{#if n > 0}b{:else}{n}{/if}{/if}{#key n}{n}c{/key}</b>{#if n > 0}r<svelte:self n={n - 1} />{/if}
