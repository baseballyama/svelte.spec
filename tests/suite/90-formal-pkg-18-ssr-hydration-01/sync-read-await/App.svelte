<script>
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { p, q = 'Q' } = $props();
	const early = q + '!';
	const c = await 'C';
</script>

<p>{p}|{early}</p>{#if p}<b>{q}</b>{:else}<i>{c}</i>{/if}{#each ['c', 'd'] as c}<u>{c}</u>{/each}
