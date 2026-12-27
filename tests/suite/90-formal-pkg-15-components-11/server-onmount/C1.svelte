<svelte:options runes />

<script>
	import { onDestroy, onMount } from 'svelte';
	import { render } from 'svelte/server';
	import { called, pick, rendered, say } from './run.js';
	import { f6 as F6 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C9 from './C9.svelte';
	let o40 = $state.raw(pick(40, () => [C9, C9, C9, C9]));
	onDestroy(() => {
		called('onDestroy', 2);
		say(1, 3);
	});
	onMount(() => {
		called('onMount', 4);
		say(3, 4);
	});
	rendered(13, render(C2, { props: { p: 5 } }));
	onDestroy(() => {
		called('onDestroy', 15);
		say(14, 5);
	});
</script>

<C4 p={1} /><div><F6 p={2} /></div><o40.C p={3} />t41;
