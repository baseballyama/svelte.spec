<svelte:options runes={true} />
<script>
	import C6_0 from './C6_0.svelte';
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
	<C6_0 {@attach a} {@attach n} />
{/if}
