<script>
	export let n;
</script>

{#key n}<i>{#if n > -1}aa{:else}b{/if}{n}</i>{#key n}{#if n > 1}{n}{:else}{n}{/if}{n}{/key}{/key}a{n}{#if n > 0}r<svelte:self n={n - 1} />{/if}
