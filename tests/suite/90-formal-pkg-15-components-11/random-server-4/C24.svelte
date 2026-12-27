<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	let { p } = $props();
	setContext('b', 42);
	say(70, 0);
	onDestroy(() => {
		called('onDestroy', 73);
		say(71, p);
		get(72, 'w5');
	});
	say(74, p);
	export function x() {
		return p;
	}
</script>

t75;
