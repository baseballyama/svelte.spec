<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{#if y}{@const a = $state.snapshot($bindable())}{/if}
