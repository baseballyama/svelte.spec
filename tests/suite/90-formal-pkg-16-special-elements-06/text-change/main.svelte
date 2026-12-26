<script>
	const s = $state({ v0: 1, v1: 'a', v2: 'ab' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>{((s.v0 % 2) === 0) ? 'even ' : 'odd '}{s.v1}</title>
	<meta name="m" />
</svelte:head>
{#each [...s.v2] as k (k)}
	<p title="p"></p>
{/each}
