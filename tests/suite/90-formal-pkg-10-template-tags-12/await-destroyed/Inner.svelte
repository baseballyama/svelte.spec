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
		{const a = await load('a' + context(0))}
		{const b = $derived(await load('b' + a + state.s0))}
		{const c = context(1) + a}
		{const d = await load('c' + c)}
		{const e = $derived(d + context(0))}
		<p>{a} {b} {c} {d} {e}</p>
	{/if}
	{#snippet pending()}<p>pending</p>{/snippet}
</svelte:boundary>
