<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { b: () => b };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	let b = $state.raw(build({fn: 'b', ret: {fn: 'undo b'}}, read));
	let shown = $state(true);
	const ops = [
		() => { b = build(1, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach ev(a)} {@attach ev(b)}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
