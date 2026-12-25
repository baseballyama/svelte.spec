<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = $state(1);
</script>

<C children={y}>{#snippet children()}k{/snippet}</C>
