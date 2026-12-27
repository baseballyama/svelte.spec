<svelte:options runes />

<script>
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 69);
		get(67, 'a');
		get(68, 'b');
	});
	$effect(() => {
		called('$effect', 71);
		say(70, p);
	});
	get(72, 'b');
	get(73, 'w57');
</script>

{p + vars[0]};t74;
