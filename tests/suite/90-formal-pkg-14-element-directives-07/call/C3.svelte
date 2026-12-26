<svelte:options runes={true} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = {  };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const b = build({fn: 'b', throws: 'boom'}, read);
	const c = build({fn: 'c', ret: {fn: 'undo c'}}, read);
	let shown = $state(true);
	const ops = [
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
