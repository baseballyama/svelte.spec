<svelte:options runes />

<script>
	import { get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(78, p);
	get(79, 'a');
</script>

t80;{p + vars[0]};t81;
