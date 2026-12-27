<script>
	import { getContext } from 'svelte';

	const state = $state({ s0: "1", s1: "x" });
	const load = async (request) => {
		console.log(`load ${request}`);
		return `(${request})`;
	};
	const context = (key) => {
		const value = getContext(key) ?? '-';
		console.log(`ctx ${key} ${value}`);
		return value;
	};
</script>

{#if true}
	{const a = context(0) + await load('a' + state.s0 + context(0)) + context(0), b = context(1) + a}
	{const c = await load('b' + b) + await load('c') + context(1)}
	{const d = context(0), e = $derived(await load('d' + c + context(0)) + state.s1)}
	{const f = context(1) + await load('e' + e) + d}
	<p>{a} {b} {c} {d} {e} {f}</p>
{/if}
