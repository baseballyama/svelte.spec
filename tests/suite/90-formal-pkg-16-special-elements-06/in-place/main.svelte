<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const s = $state({ v0: 0, v1: 'abc', v2: 1, v3: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	{#if s.v0}
		<meta name="i1" />
		<meta name="i2" />
	{/if}
	<meta name="x" />
	{#each [...s.v1] as k (k)}
		<meta name="e" />
		{#if k === s.v3}
			<meta name="sel" />
		{/if}
	{/each}
	{#key s.v2}
		<meta name="k" />
	{/key}
	<title>T</title>
</svelte:head>
<C1 {s} />
<C2 {s} />
