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
		{const a = 'a' + await load('p' + state.s0) + state.s1 + await load('q' + state.s0) + state.s0, b = a + state.s1}
		{const c = state.s0 + await load('r' + b + state.s1)}
		{const d = await load(c)}
		<p>{a} {b} {c} {d}</p>
	{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
