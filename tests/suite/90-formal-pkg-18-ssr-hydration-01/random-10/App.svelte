<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 's', ...rest } = $props();
	const c = await (rest.q ?? 'n');
</script>

<b>{p}-{p}</b>{#each [1, 2, 3] as i0}<p>{await (rest.x)}-{rest.x}</p>{#if p}<b>{await (i0)}-{rest.q}</b>{@html '<em>' + (i0 ? 1 : 2) + '</em>'}{:else}<p>{p}-{c}</p>{/if}{#if c}<p>{rest.q}-{i0}</p>{:else}<p>{rest.q}-{c}</p>{#each ['x', 'y'] as i2}<p>{await (rest.q)}-{i2}</p><span title={i2}>{rest.x}</span><span title={p}>{p}</span>{/each}{/if}{/each}{@html '<em>' + (q ? 1 : 2) + '</em>'}<i>{runs}</i>
