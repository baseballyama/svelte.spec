<svelte:options runes={false} />
<script>
	import C3_0 from './C3_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { f: () => f, o: () => o };
	let f = build({fn: 'f', ret: {fn: 'undo f'}}, read);
	let o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, label: 1, '@sym0': {fn: 'no'}, 'data-c': 'y'}, read);
	let shown = true;
	const ops = [
		() => { o = build({'@att0': {fn: 'd', ret: {fn: 'undo d'}}, 'data-c': 'z'}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C3_0 {...o} {@attach f} />
{/if}
