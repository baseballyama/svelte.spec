<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2, q, r, ...rest } = $props();
	const c = p === undefined;
</script>

<p>{rest.q}-{c}</p>{#each [1, 2, 3] as i0}<b>{r}-{rest.x}</b>{#if r}<b>{rest.q}-{q}</b>{@html '<em>' + (i0 ? 1 : 2) + '</em>'}{:else}<p>{i0}-{c}</p><span title={rest.q}>{p}</span><Child v={p} />{/if}{#if rest.x}<p>{rest.q}-{rest.x}</p><Child v={rest.q} />{/if}{/each}<Child v={c} />
