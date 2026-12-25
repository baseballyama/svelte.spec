<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{#if y}{@const a = $state(0)}{/if}
