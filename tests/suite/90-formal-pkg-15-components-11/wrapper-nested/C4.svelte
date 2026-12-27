<svelte:options runes />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { called, pick, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f5 as F5, f9 as F9 } from './functions.svelte.js';
	let { p } = $props();
	let o18 = $state.raw(pick(18, () => [F9, F9, F9, F9]));
	say(19, p);
	onMount(() => {
		called('onMount', 21);
		say(20, p);
	});
	$effect(() => {
		called('$effect', 23);
		say(22, p);
	});
	onDestroy(() => {
		called('onDestroy', 25);
		say(24, p);
	});
	export function x() {
		return p + vars[1];
	}
</script>

t26;{p + vars[1]};<F5 p={vars[0]} bind:this={refs[9]} /><div><o18.C p={vars[0] + 10} /></div>
