<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 1);
	setContext('a', 65);
	get(18, 'a');
	export function x() {
		return vars[1];
	}
</script>

t19;{p + vars[1]};
