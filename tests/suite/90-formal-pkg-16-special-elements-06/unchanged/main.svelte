<script>
	const s = $state({ v0: 1, v1: 'a', v2: 'b', v3: 'c', v4: 1 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>one {s.v0 ? s.v1 : s.v2}</title>
	{#if s.v4}
		<meta name="m" />
	{/if}
	<title>two {s.v3}</title>
</svelte:head>
<p title="t"></p>
