<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	let { p } = $props();
	let o17 = $state.raw(pick(17, () => [C5, C5, C5, C5]));
	setContext('b', 89);
	setContext('a', 10);
	get(4, 'a');
	get(5, 'b');
	get(6, 'a');
	get(7, 'b');
	export function x() {
		return vars[1];
	}
</script>

<o17.C p={p + vars[1]} /><C7 p={0} />
