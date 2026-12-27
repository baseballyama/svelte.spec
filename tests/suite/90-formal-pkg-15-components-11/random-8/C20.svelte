<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 61);
		get(60, 'b');
	});
	$effect(() => {
		called('$effect', 64);
		get(62, 'b');
		get(63, 'w34');
	});
	onDestroy(() => {
		called('onDestroy', 67);
		get(65, 'a');
		get(66, 'w40');
	});
	get(68, 'w40');
	export function x() {
		return p;
	}
</script>

{vars[1]};
