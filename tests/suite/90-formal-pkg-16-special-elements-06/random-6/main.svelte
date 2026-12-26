<script>
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C19 from './C19.svelte';
	const s = $state({ v0: 0, v1: 1, v2: 'abc', v3: 'ba', v4: 1, v5: 't28', v6: 't34', v7: 't38' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
	const D6 = $derived([C4, C5][s.v4]);
	const D21 = $derived([C8, C19][s.v4]);
</script>

<svelte:head>
	{#each [...s.v2] as k (k)}
		{#key s.v4}
			<meta name="n63" />
			<meta name="n64" />
		{/key}
	{/each}
	<C1 {s} />
</svelte:head>
{#each [...s.v3] as k (k)}
	<C3 {s} {k} />
	{#each [...s.v3] as k (k)}
		<D6 {s} {k} />
		{#each [...s.v2] as k (k)}
			<p title="n8"></p>
		{/each}
	{/each}
{/each}
<C7 {s} />
<D21 {s} />
