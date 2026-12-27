<svelte:options runes />

<script>
	import { say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(21, p);
	export function x() {
		return p + vars[0];
	}
</script>

{p};
