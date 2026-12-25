<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C><C />{#snippet children()}k{/snippet}</C>
