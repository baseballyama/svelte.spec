<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, pick, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f18 as F18, f4 as F4 } from './functions.svelte.js';
	let { p } = $props();
	let o56 = $state.raw(pick(56, () => [undefined, undefined, undefined, undefined]));
	setContext('w5', 88);
	get(6, 'w5');
	$effect(() => {
		called('$effect', 8);
		say(7, vars[1]);
	});
	export function x() {
		return p;
	}
</script>

<F4 p={vars[0]} /><o56.C p={p + vars[1]} /><F18 p={vars[0]} bind:this={refs[87]} />
