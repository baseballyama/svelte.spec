<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#if o}{@const a = (1, 2)}{@const b = ((1, 2))}{@const c = [1, 2]}{@const d = o(1, 2)}{@const e = (1, o).s}{@const f = /* c */ (1, 2)}{a}{b}{c}{d}{e}{f}{/if}
