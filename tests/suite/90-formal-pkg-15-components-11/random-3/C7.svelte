<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	get(21, 'a');
	get(22, 'b');
	get(23, 'b');
	onDestroy(() => {
		called('onDestroy', 25);
		get(24, 'a');
	});
	export function x() {
		return p + vars[1];
	}
</script>

{7};{vars[1]};{p + vars[0]};
