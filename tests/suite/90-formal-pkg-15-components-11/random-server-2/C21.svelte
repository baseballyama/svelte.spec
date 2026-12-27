<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, get, map, rendered, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f22 as F22 } from './functions.svelte.js';
	import C24 from './C24.svelte';
	let { p } = $props();
	setContext('a', 40);
	setContext('a', 28);
	say(67, p);
	get(68, 'a');
	caught(77, () => rendered(77, render(F22, { props: { p: p + vars[1] }, context: map(77, []) })));
</script>

<div><C24 p={p} /></div>
