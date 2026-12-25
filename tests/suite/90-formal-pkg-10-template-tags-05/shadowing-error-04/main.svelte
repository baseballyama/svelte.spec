<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = $state(1);
</script>

<C bind:y>{#snippet y()}q{/snippet}</C>
