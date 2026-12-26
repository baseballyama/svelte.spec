<svelte:options runes={false} />
<script>
	import C1_0 from './C1_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { o: () => o };
	let o = build({'@att0': {fn: 'a', ret: {fn: 'undo a'}}, 'data-c': 'y'}, read);
	let shown = true;
	const ops = [
		() => { },
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C1_0 o={o} />
{/if}
