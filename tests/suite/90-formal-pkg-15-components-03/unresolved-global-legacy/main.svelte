<script>
	import A from './A.svelte';
	import B from './B.svelte';
	import C from './C.svelte';
	globalThis.Global_legacy = A;
	globalThis.global_legacy = { Card: B };
</script>

<Global_legacy />{#each [C] as X}<Global_legacy /><X /><global_legacy.Card />{/each}
