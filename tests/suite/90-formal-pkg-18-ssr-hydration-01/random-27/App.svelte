<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 's', ...rest } = $props();
	const c = rest.x === 3;
</script>

<b>{rest.x}-{p}</b>{@html '<em>' + (c ? 1 : 2) + '</em>'}<div><b>{rest.q}-{rest.x}</b>{#if p}<b>{rest.q}-{rest.x}</b><Child w={rest.q} v={p} />{/if}</div><svelte:head><meta name={rest.q}></svelte:head>
