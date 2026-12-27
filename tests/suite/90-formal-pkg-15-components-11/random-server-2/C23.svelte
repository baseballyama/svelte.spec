<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(70, vars[0]);
	onDestroy(() => {
		called('onDestroy', 73);
		get(71, 'a');
		say(72, p);
	});
	get(74, 'b');
</script>

t75;{7};t76;
