<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p = 3, ...rest } = $props();
	const c = hydratable("k", () => [rest.q, '']);
</script>

<p>{p}-{rest.x}</p>{#if rest.x}<p>{p}-{p}</p>{:else}<p>{rest.q}-{p}</p>{/if}<svelte:head><meta name={rest.q}></svelte:head>
