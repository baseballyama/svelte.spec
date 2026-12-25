<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<C>{#if y}{/if}{#snippet children()}k{/snippet}</C>
