<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, get, refs, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f17 as F17 } from './functions.svelte.js';
	import C16 from './C16.svelte';
	import C20 from './C20.svelte';
	let { p } = $props();
	setContext('b', 20);
	get(35, 'a');
	caught(39, () => rendered(39, render(C16, { props: { p: vars[0] } })));
</script>

t40;<F17 p={p} bind:this={refs[49]} /><div><C20 p={p} /></div>
