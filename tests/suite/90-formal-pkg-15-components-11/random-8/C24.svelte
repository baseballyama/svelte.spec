<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 75);
	setContext('w34', 63);
	onMount(() => {
		called('onMount', 78);
		get(76, 'w75');
		get(77, 'b');
	});
	say(79, p + vars[1]);
	get(80, 'w34');
	onMount(() => {
		called('onMount', 82);
		get(81, 'w40');
	});
	export function x() {
		return p;
	}
</script>

{p + vars[1]};{vars[0]};t83;
