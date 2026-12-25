<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C>{@const a = 1}{#snippet children()}k{/snippet}</C>
