<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = '<&', q } = $props();
	const c = p === true;
</script>

<p>{p}-{q}</p><div><b>{c}-{p}</b>{#if q}<b>{p}-{q}</b>{#each ['x', 'y'] as i2}<b>{i2}-{i2}</b><span title={p}>{c}</span>{@html '<em>' + (q ? 1 : 2) + '</em>'}{/each}{/if}</div>{@html '<em>' + (c ? 1 : 2) + '</em>'}<i>{runs}</i>
