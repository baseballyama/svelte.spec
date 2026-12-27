<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C3 from './C3.svelte';
	let { p } = $props();
	setContext('b', 37);
	say(1, p + vars[0]);
	get(2, 'b');
	export function x() {
		return p;
	}
</script>

t3;<C3 p={p + vars[1]} bind:this={refs[20]} />
