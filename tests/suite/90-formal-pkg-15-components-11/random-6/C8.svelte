<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w15', 50);
	setContext('w15', 27);
	say(25, p);
	get(26, 'w15');
	$effect(() => {
		called('$effect', 28);
		say(27, p);
	});
	onDestroy(() => {
		called('onDestroy', 31);
		say(29, p + vars[1]);
		get(30, 'w15');
	});
	export function x() {
		return p + vars[1];
	}
</script>

t32;{0};{p};
