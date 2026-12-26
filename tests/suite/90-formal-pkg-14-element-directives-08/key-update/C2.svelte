<svelte:options runes={true} />
<script>
	import C2_0 from './C2_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n, o: () => o };
	let n = $state.raw(build(1, read));
	let o = $state.raw(build({'@att0': {fn: 'a', ret: {fn: 'undo a'}, reads: ['n']}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { n = build(2, read); },
		() => { n = build(3, read); o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}, reads: ['n']}, '@att1': {fn: 'c', ret: {fn: 'undo c'}}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C2_0 o={o} />
{/if}
