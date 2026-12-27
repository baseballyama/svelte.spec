<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f13 as F13 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	setContext('b', 38);
	setContext('b', 62);
	caught(39, () => rendered(39, render(C2, { props: { p: 2 } })));
	export function x() {
		return vars[1];
	}
</script>

<F13 p={vars[0]} />t83;
