<svelte:options runes />

<script>
	import { get, pick } from './run.js';
	import { f3 as F3, f7 as F7 } from './functions.svelte.js';
	let o34 = $state.raw(pick(34, () => [F7, F7, F7, F7]));
	get(1, 'a');
	get(2, 'b');
	get(3, 'c');
</script>

<F3 p={5} /><div><o34.C p={1} /></div>
