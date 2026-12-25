<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = '', q = null, ...rest } = $props();
	const c = p === null;
</script>

<b>{rest.q}-{q}</b>{#if p}<p>{rest.q}-{rest.x}</p><span title={q}>{p}</span>{:else}<p>{p}-{q}</p><span title={q}>{rest.q}</span>{@html '<em>' + (q ? 1 : 2) + '</em>'}{/if}<span title={rest.q}>{c}</span><span title={rest.x}>{rest.q}</span><svelte:head><meta name={rest.x}></svelte:head>
