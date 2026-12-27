<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	get(18, 'w9');
	get(19, 'w17');
	say(20, 2);
	onDestroy(() => {
		called('onDestroy', 22);
		get(21, 'w5');
	});
	export function x() {
		return 6;
	}
</script>

{vars[1]};t23;t24;
