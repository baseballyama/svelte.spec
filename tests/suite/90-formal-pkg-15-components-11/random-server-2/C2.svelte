<svelte:options runes />

<script>
	import { get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import { f3 as F3 } from './functions.svelte.js';
	import C8 from './C8.svelte';
	let o26 = $state.raw(pick(26, () => [F3, F3, F3, F3]));
	get(2, 'a');
</script>

<o26.C p={vars[1]} /><div><C8 p={vars[1]} /></div>
