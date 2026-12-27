<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C2 from './C2.svelte';
	let { p } = $props();
	let o22 = $state.raw(pick(22, () => [null, null, null, null]));
	setContext('b', 45);
	say(1, vars[0]);
	export function x() {
		return 2;
	}
</script>

<div><C2 p={p + vars[0]} /></div><o22.C p={p + vars[0]} />{p + vars[0]};
