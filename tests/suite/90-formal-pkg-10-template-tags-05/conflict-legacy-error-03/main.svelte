<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C>{#snippet children()}k{/snippet}<C slot="x" /></C>
