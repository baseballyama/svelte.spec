<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	const s = $state({ v0: 1, v1: 0, v2: 'a', v3: 'ab', v4: 1, v5: undefined, v6: 't30', v7: 't32' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
	const D3 = $derived([C1, C2][s.v4]);
	const D6 = $derived([C4, C5][s.v4]);
</script>

{#each [...s.v3] as k (k)}
	{#if s.v0}
		<D3 {s} {k} />
	{:else}
		{#key s.v4}
			<p title="n2"></p>
			<p title="n3"></p>
		{/key}
		<D6 {s} {k} />
	{/if}
{/each}
<svelte:head>
	{#each [...s.v2] as k (k)}
		{#each [...s.v2] as k (k)}
			<meta name="n26" />
			<meta name="n27" />
		{/each}
		{#key s.v4}
			<meta name="n28" />
			<meta name="n29" />
		{/key}
	{/each}
	{#key s.v4}
		<meta name="n30" />
		{#if s.v1}
			<meta name="n31" />
		{:else}
			<meta name="n32" />
			<meta name="n33" />
		{/if}
		<title>n34 {s.v0 ? s.v6 : s.v7} {3}</title>
	{/key}
</svelte:head>
{#if s.v0}
	<div title="n12">
		{#each [...s.v2] as k (k)}
			<p title="n13"></p>
			<p title="n14"></p>
		{/each}
	</div>
{/if}
<C7 {s} />
