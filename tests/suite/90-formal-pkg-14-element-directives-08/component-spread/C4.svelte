<svelte:options runes={true} />
<script>
	import C4_0 from './C4_0.svelte';
	import { build, handled, inline } from './lib.js';
	const read = { n: () => n };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let n = $state.raw(build(1, read));
	let shown = $state.raw(true);
	const ops = [
	];
	export function op(k) {
		ops[k]();
	}
</script>

{#if shown}
	<C4_0 {@attach a} {@attach 1} />
{/if}
