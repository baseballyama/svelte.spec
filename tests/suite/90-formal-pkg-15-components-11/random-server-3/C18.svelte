<svelte:options runes />

<script>
	import { onDestroy, unmount } from 'svelte';
	import { called, caught, get, say } from './run.js';
	import C19 from './C19.svelte';
	let { p } = $props();
	say(42, 2);
	$effect(() => {
		called('$effect', 45);
		caught(44, () => unmount(C19));
	});
	say(46, 3);
	onDestroy(() => {
		called('onDestroy', 48);
		get(47, 'a');
	});
	export function x() {
		return p;
	}
</script>

{1};
