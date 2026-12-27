<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 15);
		say(13, p + vars[0]);
		say(14, p);
	});
	onDestroy(() => {
		called('onDestroy', 17);
		get(16, 'w12');
	});
	export function x() {
		return p;
	}
</script>

<C6 p={0} /><C7 p={p + vars[0]} bind:this={refs[29]} />
