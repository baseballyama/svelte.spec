<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	const s = $state({ v0: 0, v1: 1, v2: 'ba', v3: 'ab', v4: 1, v5: 't18', v6: undefined, v7: 't24' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	{#if s.v1}
		{#if s.v0}
			<meta name="n21" />
			<meta name="n22" />
		{/if}
		{#if s.v1}
			<meta name="n23" />
			<meta name="n24" />
		{:else}
			<meta name="n25" />
		{/if}
		<title>n26 {s.v0 ? s.v7 : s.v7} {s.v7}</title>
	{/if}
</svelte:head>
{#key s.v4}
	<C1 {s} />
	<C2 {s} />
{/key}
{#if s.v1}
	<C4 {s} />
{:else}
	{#key s.v4}
		{#if s.v1}
			<p title="n16"></p>
			<p title="n17"></p>
		{:else}
			<p title="n18"></p>
			<p title="n19"></p>
		{/if}
		{#if s.v1}
			<p title="n20"></p>
		{/if}
	{/key}
{/if}
