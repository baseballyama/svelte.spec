<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { pick } from './run.js';
	import { f3 as F3 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	let o2 = $state.raw(pick(2, () => [undefined, undefined, undefined, undefined]));
	let o4 = $state.raw(pick(4, () => [null, null, null, null]));
	let o5 = $state.raw(pick(5, () => [null, null, null, null]));
	let o8 = $state.raw(pick(8, () => [C2, C2, C2, C2]));
	let o11 = $state.raw(pick(11, () => [F3, F3, F3, F3]));
	setContext('k', 'v');
</script>

t1;<o2.C p={0} />t3;<o4.C p={0} /><div><o5.C p={0} /></div><o8.C p={1} /><o11.C p={2} />t12;
