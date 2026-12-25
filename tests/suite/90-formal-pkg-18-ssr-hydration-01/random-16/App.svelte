<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = '', ...rest } = $props();
	const c = rest.q === 's';
</script>

<b>{rest.x}-{p}</b>{@html '<em>' + (p ? 1 : 2) + '</em>'}<div><p>{rest.q}-{p}</p></div><svelte:head><meta name={rest.q}></svelte:head><i>{runs}</i>
