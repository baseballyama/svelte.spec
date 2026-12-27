<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 36);
		say(35, p + vars[1]);
	});
	onDestroy(() => {
		called('onDestroy', 38);
		get(37, 'b');
	});
	say(39, p + vars[1]);
</script>

{vars[0]};
