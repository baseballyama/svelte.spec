<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = '', q = 3, r = undefined, ...rest } = $props();
	const c = rest.x === '<&';
</script>

<p>{r}-{rest.q}</p>{#if r}<p>{r}-{r}</p>{#if rest.q}<p>{r}-{c}</p>{/if}<div><p>{rest.q}-{rest.q}</p></div>{:else}<b>{q}-{rest.x}</b>{#if c}<p>{p}-{p}</p>{#each [] as i2}<b>{i2}-{c}</b><span title={p}>{rest.x}</span>{/each}<Child v={r} />{/if}{/if}<svelte:head><meta name={rest.q}></svelte:head><i>{runs}</i>
