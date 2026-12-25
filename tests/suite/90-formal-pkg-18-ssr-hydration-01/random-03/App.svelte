<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 1 + 2 } = $props();
	const c = p === 's';
</script>

<b>{c}-{c}</b><Child v={p} />{#if p}<b>{p}-{p}</b>{#each [] as i1}<b>{i1}-{i1}</b>{#if p}<b>{i1}-{i1}</b>{:else}<p>{p}-{i1}</p>{@html '<em>' + (i1 ? 1 : 2) + '</em>'}{@html '<em>' + (p ? 1 : 2) + '</em>'}{/if}{#each ['x', 'y'] as i2}<p>{i2}-{i1}</p>{@html '<em>' + (c ? 1 : 2) + '</em>'}{/each}{/each}{:else}<p>{p}-{c}</p>{/if}<svelte:head><meta name={p}></svelte:head>
