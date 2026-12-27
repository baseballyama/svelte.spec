<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, pick, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f7 as F7, f9 as F9 } from './functions.svelte.js';
	import C6 from './C6.svelte';
	let { p } = $props();
	let o33 = $state.raw(pick(33, () => [F7, F7, F7, F7]));
	setContext('w15', 81);
	$effect(() => {
		called('$effect', 17);
		say(16, 4);
	});
	export function x() {
		return p + vars[0];
	}
</script>

<C6 p={p + vars[0]} bind:this={refs[23]} /><o33.C p={p} /><F9 p={vars[1]} bind:this={refs[40]} />
