<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 86);
	setContext('w80', 58);
	onDestroy(() => {
		called('onDestroy', 112);
		get(110, 'w87');
		get(111, 'a');
	});
	get(113, 'w87');
</script>

t114;{p + vars[1]};
