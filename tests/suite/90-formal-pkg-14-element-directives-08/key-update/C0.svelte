<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = $state.raw(build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}, 'data-r': 1}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}, 'data-r': 2}, read); },
		() => { o = build({'@att0': {fn: 'c', ret: {fn: 'undo c'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}, 'data-r': 2}, read); },
		() => { o = build({'@att1': {fn: 'b', ret: {fn: 'undo b'}}, '@att0': null}, read); },
		() => { o = build({'@att1': {fn: 'b', ret: {fn: 'undo b'}}, '@att0': 0}, read); },
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}}, read); },
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, 'data-r': 3}, read); },
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'd', ret: {fn: 'undo d'}}, '@att2': {fn: 'e', ret: {fn: 'undo e'}}}, read); },
		() => { o = build(null, read); },
		() => { o = build({'@att0': {fn: 'f'}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 o={o} />
{/if}
