<script>
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	const s = $state({ v0: '0', v1: '0', v2: '0', v3: '0', v4: 'pq' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<C1 {s} />
{#each [...s.v4] as k (k)}
	<C3 {s} {k} />
{/each}
<svelte:head>
	<title>A{s.v0}</title>
	{#each [...s.v4] as k (k)}
		<title>B{k}{s.v1}</title>
	{/each}
	<meta name="a" />
</svelte:head>
