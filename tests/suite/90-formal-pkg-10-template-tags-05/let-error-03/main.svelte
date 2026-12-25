<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{#if y}<svelte:self let:x>{#snippet children()}k{/snippet}</svelte:self>{/if}
