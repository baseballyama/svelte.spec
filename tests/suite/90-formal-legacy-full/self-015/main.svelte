<script>
	export let n;
</script>

{n}c{#if n > -1}{#if n > 1}<span>bb</span>{#key n}aa{/key}{:else}<span>{n}</span>{/if}{/if}{#if n > 0}r<svelte:self n={n - 1} />{/if}
