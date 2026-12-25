<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	const h = hydratable("k-object<\/script>", () => ({ a: [1, null, undefined], b: 'é' }));
	const more = hydratable("more", () => 'second');
</script>

<p>{h.b}</p><p>{more}</p><svelte:head><meta name={'m'}></svelte:head>
