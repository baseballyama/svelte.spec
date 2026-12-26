<svelte:options runes={true} />

<script>
	import { deriveds, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f11, f12, f13, f14 } from './helpers.svelte.js';

	let { children } = $props();
	f11();
	const d2 = $derived.by(() => {
		states.now[1];
		f12();
		return {};
	});
	deriveds[2] = () => d2;
	deriveds[2]?.();
</script>

{@render children?.()}
{text(() => {
	states.now[0];
	f13();
	deriveds[2]?.();
})}
{text(() => {
	f14();
	deriveds[0]?.();
})}
