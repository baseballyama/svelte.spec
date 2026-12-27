<svelte:options runes />

<script>
	import { hydrate, onDestroy } from 'svelte';
	import { called, caught, host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C14 from './C14.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 41);
		caught(39, () => opened(39, hydrate(C14, { target: host(39, true), props: { p: 0 } })));
		say(40, p);
	});
	say(42, p + vars[1]);
	export function x() {
		return 2;
	}
</script>

{vars[1]};t43;t44;
