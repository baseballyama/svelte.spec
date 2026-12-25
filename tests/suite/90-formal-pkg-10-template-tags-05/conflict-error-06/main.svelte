<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<p><svelte:component this={C}>{#snippet children()}k{/snippet}y</svelte:component></p>
