<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f31 as F31 } from './functions.svelte.js';
	let { p } = $props();
	setContext('w90', 16);
	get(95, 'b');
	say(96, 6);
	export function x() {
		return vars[0];
	}
</script>

<F31 p={p} />
