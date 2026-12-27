<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f23 as F23, f25 as F25 } from './functions.svelte.js';
	let { p } = $props();
	let o80 = $state.raw(pick(80, () => [F23, F23, F23, F23]));
	let o81 = $state.raw(pick(81, () => [null, null, null, null]));
	setContext('b', 62);
	setContext('a', 5);
	get(70, 'a');
	say(71, p + vars[1]);
	export function x() {
		return p;
	}
</script>

<o80.C p={p + vars[1]} /><o81.C p={p + vars[1]} /><div><F25 p={p} /></div>
