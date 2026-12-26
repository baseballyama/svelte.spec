<script>
	const s = $state({ v0: undefined, v1: null, v2: false, v3: 'z' });
	export const page = {
		set: (i, value) => void (s[`v${i}`] = value)
	};
</script>

<svelte:head>
	<title>a{s.v0}b{s.v1}c{s.v2}{s.v3}</title>
</svelte:head>
