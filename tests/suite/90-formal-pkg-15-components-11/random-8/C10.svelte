<svelte:options runes />

<script>
	import { get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	get(25, 'w24');
	get(26, 'a');
	say(27, vars[0]);
	say(28, 4);
</script>

{vars[0]};t29;{p};
