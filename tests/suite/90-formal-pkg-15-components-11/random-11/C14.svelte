<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('b', 61);
	setContext('b', 42);
	get(59, 'a');
	export function x() {
		return vars[1];
	}
</script>

{vars[0]};
