<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const a = build({fn: 'a', ret: {tag: 'a', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const c = build({fn: 'c', ret: {tag: 'c', update: {fn: 'update'}, destroy: {fn: 'destroy'}}});
	const o = build({tag: 'o', z: null});
	let shown = $state(true);
	const ops = [
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p use:a use:o?.z.b use:c></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
