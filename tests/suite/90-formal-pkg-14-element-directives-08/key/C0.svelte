<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	const u = build({'@att1': {fn: 'c', ret: {fn: 'undo c'}}, 'data-b': 3}, read);
	let o = $state.raw(build({'data-a': 'x', '@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@sym0': {fn: 'no'}, '@att3': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'b'}, '@att2': null, '@att4': 0, 'data-c': 'y'}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 o={o} />
{/if}
