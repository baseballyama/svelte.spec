<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({fn: 'b', ret: {tag: 'b', update: {fn: 'update', throws: 'boom'}, destroy: {fn: 'destroy'}}});
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { x = build(2); },
		() => { x = build(7); },
		() => { x = build(8); },
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p use:a={ev(x)} use:b={ev(x % 5)}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
