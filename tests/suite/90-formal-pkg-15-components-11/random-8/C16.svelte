<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	onDestroy(() => {
		called('onDestroy', 44);
		get(42, 'w34');
		say(43, 1);
	});
	get(45, 'a');
	$effect(() => {
		called('$effect', 47);
		say(46, 5);
	});
	$effect(() => {
		called('$effect', 49);
		get(48, 'b');
	});
</script>

{vars[0]};
