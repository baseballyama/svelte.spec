<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, pick } from './run.js';
	import { f3 as F3 } from './functions.svelte.js';
	let { p } = $props();
	let o118 = $state.raw(pick(118, () => [F3, F3, F3, F3]));
	setContext('b', 79);
	get(1, 'a');
	get(2, 'b');
	export function x() {
		return 3;
	}
</script>

<o118.C p={p} />{0};
