<script>
	const s = $state({ v0: null, v1: 0 });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>{s.v0}</title>
</svelte:head>
<p title="t"></p>
