<svelte:options runes={true} />
<script>
	import C0_0 from './C0_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = $state.raw(build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { o = build({}, read); },
		() => { o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C0_0 o={o} />
{/if}
