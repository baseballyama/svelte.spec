<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C><svelte:element this={'p'} slot="x">y</svelte:element>{#snippet children()}k{/snippet}</C>
