<svelte:options runes />

<script>
	import { render } from 'svelte/server';
	import { caught, map, pick, rendered, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10, f12 as F12, f15 as F15, f6 as F6, f8 as F8 } from './functions.svelte.js';
	let { p } = $props();
	let o36 = $state.raw(pick(36, () => [F10, F10, F10, F10]));
	let o55 = $state.raw(pick(55, () => [F15, F15, F15, F15]));
	caught(16, () => rendered(16, render(F6, { props: { p: 4 } })));
	caught(25, () => rendered(25, render(F8, { props: { p: 4 }, context: map(25, [['b', 24], ['w5', 46]]) })));
	say(26, p);
	export function x() {
		return vars[1];
	}
</script>

<o36.C p={p} /><F12 p={p} /><o55.C p={3} />
