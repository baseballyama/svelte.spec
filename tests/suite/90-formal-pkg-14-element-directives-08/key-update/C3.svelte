<svelte:options runes={true} />
<script>
	import C3_0 from './C3_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = $state.raw(build({'@att0': {fn: 'a', ret: {fn: 'undo a', throws: 'boom a'}}, '@att1': {fn: 'b', ret: {fn: 'undo b'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { o = build({'@att1': {fn: 'b', ret: {fn: 'undo b'}}}, read); },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C3_0 o={o} />
{/if}
