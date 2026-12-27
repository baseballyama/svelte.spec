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
		{const a = await load('a') + state.s0}
		{const b = $derived(a + await load('d' + state.s0) + state.s1)}
		{const c = b + '!', d = $derived(state.s2 + await load('e' + b + c))}
		{const e = $derived(d + state.s1)}
		<p>{a} {b} {c} {d} {e}</p>
	{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
