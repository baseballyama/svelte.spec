<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	let o41 = $state.raw(pick(41, () => [null, null, null, null]));
	setContext('w1', 57);
	setContext('a', 37);
	get(36, 'a');
	get(37, 'w1');
	$effect(() => {
		called('$effect', 39);
		get(38, 'b');
	});
	get(40, 'b');
	export function x() {
		return vars[0];
	}
</script>

<o41.C p={p} />
