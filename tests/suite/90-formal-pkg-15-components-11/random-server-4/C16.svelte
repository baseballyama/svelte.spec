<svelte:options runes />

<script>
	import { onMount, setContext, unmount } from 'svelte';
	import { called, caught, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C17 from './C17.svelte';
	let { p } = $props();
	setContext('a', 76);
	setContext('w5', 33);
	onMount(() => {
		called('onMount', 49);
		get(46, 'w9');
		caught(48, () => unmount(C17));
	});
	get(50, 'a');
	say(51, vars[1]);
	get(52, 'b');
	export function x() {
		return p;
	}
</script>

t53;t54;
