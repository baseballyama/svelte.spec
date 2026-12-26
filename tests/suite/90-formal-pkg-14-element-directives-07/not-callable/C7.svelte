<svelte:options runes={false} />
<script>
	import { build, ev, handled } from './lib.js';
	const read = {  };
	const a = build({fn: 'a', ret: {fn: 'undo a'}}, read);
	const b = build({tag: 'object'}, read);
	let shown = true;
	const ops = [
		() => { shown = false; },
	];
	export function op(k) {
		ops[k]();
	}
</script>

<svelte:boundary onerror={handled}>
	{#if shown}<p {@attach ev(a)} {@attach ev(b)} {@attach ev(a)}></p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
