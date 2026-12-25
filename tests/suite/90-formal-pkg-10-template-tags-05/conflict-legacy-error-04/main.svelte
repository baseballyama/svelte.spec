<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C>{#snippet children()}k{/snippet}<svelte:fragment slot="x">y</svelte:fragment></C>
