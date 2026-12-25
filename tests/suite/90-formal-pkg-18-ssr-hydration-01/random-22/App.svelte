<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = null, ...rest } = $props();
	const c = p === undefined;
</script>

<b>{c}-{rest.q}</b>{#each [1, 2, 3] as i0}<b>{c}-{i0}</b>{/each}{@html '<em>' + (p ? 1 : 2) + '</em>'}<span title={rest.x}>{rest.x}</span><svelte:head><meta name={rest.x}></svelte:head><i>{runs}</i>
