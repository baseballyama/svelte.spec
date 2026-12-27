<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10 } from './functions.svelte.js';
	import C9 from './C9.svelte';
	let { p } = $props();
	setContext('b', 66);
	setContext('a', 37);
	caught(32, () => rendered(32, render(C9, { props: { p: vars[1] } })));
</script>

t33;<div><F10 p={vars[1]} /></div>{p + vars[1]};
