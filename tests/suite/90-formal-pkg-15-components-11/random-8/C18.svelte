<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w34', 29);
	setContext('w34', 17);
	get(52, 'w34');
	get(53, 'w34');
	say(54, p + vars[0]);
	get(55, 'w40');
	export function x() {
		return p;
	}
</script>

t56;
