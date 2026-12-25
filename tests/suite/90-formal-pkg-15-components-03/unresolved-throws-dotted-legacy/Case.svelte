<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
</script>

{#each [{ Card: A }] as missing}<missing.Card />{/each}<missing.Card />
