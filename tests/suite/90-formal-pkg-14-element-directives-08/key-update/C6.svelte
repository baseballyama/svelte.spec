<svelte:options runes={true} />
<script>
	import C6_0 from './C6_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = $state.raw(build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}, '@att2': {fn: 'c', ret: {fn: 'undo c'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, '@att1': 1, '@att2': {fn: 'c', ret: {fn: 'undo c'}}}, read); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
{#if shown}
	<C6_0 o={o} />
{/if}
{#snippet failed()}failed{/snippet}
</svelte:boundary>
