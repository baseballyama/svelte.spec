<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	const h = hydratable("k-number<\/script>", () => 1 + 1);
	const more = hydratable("more", () => 'second');
</script>

<p>{h}</p><p>{more}</p><svelte:head><meta name={'m'}></svelte:head>
