<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, map, rendered } from './run.js';
	import { f5 as F5, f7 as F7 } from './functions.svelte.js';
	setContext('b', 82);
	setContext('a', 89);
	get(13, 'a');
	onDestroy(() => {
		called('onDestroy', 16);
		get(14, 'b');
		get(15, 'a');
	});
	get(17, 'a');
	caught(23, () => rendered(23, render(F5, { props: { p: 6 }, context: map(23, [['b', 76]]) })));
</script>

<div><F7 p={4} /></div>{1};
