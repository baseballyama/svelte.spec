<svelte:options runes />

<script>
	import { pick } from './run.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	let o5 = $state.raw(pick(5, () => [C2, C3]));
	let o8 = $state.raw(pick(8, () => [null, C4]));
	let o11 = $state.raw(pick(11, () => [undefined, C5]));
</script>

<o5.C p={1} /><o8.C p={0} /><o11.C p={0} /><C6 p={0} />
