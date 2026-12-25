<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 's', r = 3, ...rest } = $props();
	const c = rest.x === null;
</script>

<p>{rest.x}-{rest.q}</p><div><p>{q}-{q}</p><div><b>{p}-{q}</b></div><span title={rest.q}>{rest.q}</span></div><i>{runs}</i>
