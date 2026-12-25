<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	globalThis.Global_runes = A;
	globalThis.global_runes = { Card: B };
</script>

<Global_runes />{#each [C] as X}<Global_runes /><X /><global_runes.Card />{/each}
