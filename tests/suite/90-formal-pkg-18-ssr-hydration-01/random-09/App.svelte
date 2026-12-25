<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 0, r } = $props();
	const c = q === '';
</script>

<b>{r}-{q}</b>{#each [] as i0}<p>{p}-{i0}</p><Child w={c} v={r} />{/each}<div><b>{r}-{q}</b><span title={r}>{r}</span><span title={p}>{r}</span></div><Child v={c} /><svelte:head><meta name={p}></svelte:head><i>{runs}</i>
