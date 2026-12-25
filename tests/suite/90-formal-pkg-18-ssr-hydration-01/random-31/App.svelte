<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q } = $props();
	const c = await (p ?? 'n');
	const d = p === undefined;
</script>

<b>{await (p)}-{d}</b>{@html '<em>' + (c ? 1 : 2) + '</em>'}<svelte:head><meta name={p}></svelte:head><i>{runs}</i>
