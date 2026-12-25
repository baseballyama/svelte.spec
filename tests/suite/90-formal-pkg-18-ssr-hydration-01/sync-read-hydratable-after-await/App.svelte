<script>
	import { hydratable } from 'svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 'Q' } = $props();
	const early = q + '!';
	const c = await 1;
	const d = hydratable("k", () => 'D');
</script>

<p>{p}|{early}</p>{#if p}<b>{q}</b>{:else}<i>{d}</i>{/if}{#each ['c', 'd'] as d}<u>{d}</u>{/each}
