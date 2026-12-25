<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#if o}{@const a = b}{@const b = c}{@const c = a}{/if}
