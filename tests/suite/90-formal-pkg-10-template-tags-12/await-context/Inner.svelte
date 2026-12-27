<script>
	import { getContext } from 'svelte';
	import { state, load } from './state.svelte.js';

	const context = (key) => {
		const value = getContext(key) ?? '-';
		console.log(`ctx ${key} ${value}`);
		return value;
	};
</script>

<svelte:boundary>
	{#if true}
		{const a = context(0) + await load('a' + context(0)) + context(0) + await load('b' + context(1)) + context(1), b = context(0), c = context(1) + await load('c' + b) + context(0), d = $derived(b + state.s0)}
		{const e = context(1), f = $derived(await load('d' + context(0) + state.s0) + context(0))}
		{const g = context(0), h = $derived(d + await load('e' + context(1) + f))}
		<p>{a} {b} {c} {d} {e} {f} {g} {h}</p>
	{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
