<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const b = build({tag: 'object'});
	const c = build({fn: 'c', ret: {tag: 'c', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	let x = $state.raw(build(1));
	let shown = $state(true);
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p use:a use:b={ev(x)} use:c></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
