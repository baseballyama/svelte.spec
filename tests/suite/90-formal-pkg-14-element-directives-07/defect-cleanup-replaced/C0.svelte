<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = { b: () => b };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const c = build({fn: 'c', ret: {fn: 'undo c'}}, read);
	let b = $state.raw(build({fn: 'b', ret: {fn: 'undo b', throws: 'boom'}}, read));
	let shown = $state(true);
	const ops = [
		() => { b = build({fn: 'd', ret: {fn: 'undo d'}}, read); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach ev(a)} {@attach ev(b)} {@attach ev(c)}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
