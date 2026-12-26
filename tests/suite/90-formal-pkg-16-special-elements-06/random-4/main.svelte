<script>
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C27 from './C27.svelte';
	import C33 from './C33.svelte';
	import C34 from './C34.svelte';
	const s = $state({ v0: 1, v1: 1, v2: '', v3: '', v4: 0, v5: 't16', v6: undefined, v7: 't26' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
	const D20 = $derived([C1, C5][s.v4]);
	const D32 = $derived([C22, C27][s.v4]);
</script>

<D20 {s} />
<C21 {s} />
<svelte:head>
	<D32 {s} />
	{#if s.v0}
		<C33 {s} />
		{#if s.v0}
			<meta name="n98" />
		{:else}
			<meta name="n99" />
			<meta name="n100" />
		{/if}
		<title>n101 {s.v7}</title>
	{/if}
</svelte:head>
<C34 {s} />
