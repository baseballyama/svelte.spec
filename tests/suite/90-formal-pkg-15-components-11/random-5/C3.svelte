<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import C4 from './C4.svelte';
	let o11 = $state.raw(pick(11, () => [C4, C4, C4, C4]));
	setContext('a', 83);
	setContext('a', 84);
	get(2, 'b');
</script>

<o11.C p={vars[1]} />t12;
