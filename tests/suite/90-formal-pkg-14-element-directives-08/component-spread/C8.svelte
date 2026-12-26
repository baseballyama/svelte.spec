<svelte:options runes={true} />
<script>
	import C8_0 from './C8_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	const c = build({m: {fn: 'c', ret: {fn: 'undo c'}}}, read);
	let o = $state.raw(build({m: {fn: 'm', ret: {fn: 'undo m'}}}, read));
	let shown = $state.raw(true);
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C8_0 {@attach o.m} {@attach c.m} />
{/if}
