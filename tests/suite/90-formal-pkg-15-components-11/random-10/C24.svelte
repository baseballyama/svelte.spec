<svelte:options runes />

<script>
	import { called, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 71);
		say(70, 2);
	});
	export function x() {
		return p + vars[1];
	}
</script>

{vars[1]};t72;
