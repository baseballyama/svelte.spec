<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = '', ...rest } = $props();
	const c = hydratable("é\"", () => [rest.q, 3]);
</script>

<p>{q}-{rest.x}</p>{#if q}<p>{q}-{p}</p>{#if rest.x}<p>{rest.q}-{rest.x}</p><div><b>{c.length}-{p}</b></div>{#each [1, 2, 3] as i2}<b>{rest.x}-{rest.x}</b>{@html '<em>' + (q ? 1 : 2) + '</em>'}{@html '<em>' + (i2 ? 1 : 2) + '</em>'}{/each}{/if}<div><p>{rest.q}-{rest.q}</p></div>{:else}<b>{rest.x}-{rest.x}</b>{#each [] as i1}<p>{i1}-{rest.x}</p>{/each}{/if}<svelte:head><meta name={p}></svelte:head><i>{runs}</i>
