<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, rendered, say } from './run.js';
	import { f14 as F14 } from './functions.svelte.js';
	let { p } = $props();
	setContext('w1', 35);
	caught(51, () => rendered(51, render(F14, { props: { p: 4 } })));
	get(52, 'b');
	onDestroy(() => {
		called('onDestroy', 54);
		say(53, p);
	});
</script>

{4};
