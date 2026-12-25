<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, q = 1 + 2, r } = $props();
	const c = p === true;
</script>

<p>{r}-{q}</p>{#if p}<b>{r}-{p}</b>{/if}{#if c}<p>{q}-{q}</p>{@html '<em>' + (p ? 1 : 2) + '</em>'}{:else}<p>{p}-{p}</p><div><b>{r}-{q}</b><span title={p}>{q}</span></div>{@html '<em>' + (r ? 1 : 2) + '</em>'}{/if}<svelte:head><meta name={p}></svelte:head>
