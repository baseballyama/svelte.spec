<svelte:options runes />

<script>
	import { pick } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	let o4 = $state.raw(pick(4, () => [null, C2]));
	let o8 = $state.raw(pick(8, () => [undefined, C3]));
</script>

t1;<o4.C p={0} />t5;<o8.C p={0} /><C4 p={0} />
