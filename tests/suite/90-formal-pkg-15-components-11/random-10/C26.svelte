<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('b', 9);
	setContext('w65', 26);
	get(81, 'w80');
	onDestroy(() => {
		called('onDestroy', 84);
		get(82, 'a');
		say(83, vars[1]);
	});
	export function x() {
		return vars[1];
	}
</script>

{p};
