<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{#if y}<svelte:self>{#snippet children()}k{/snippet}y</svelte:self>{/if}
