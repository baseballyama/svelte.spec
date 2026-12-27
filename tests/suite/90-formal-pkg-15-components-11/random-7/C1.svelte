<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	import C2 from './C2.svelte';
	setContext('a', 8);
	setContext('a', 14);
	get(1, 'b');
	export function x() {
		return vars[1];
	}
</script>

<C2 p={vars[0]} />
