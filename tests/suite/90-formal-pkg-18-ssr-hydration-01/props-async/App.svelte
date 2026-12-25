<script>
	import Child from './Child.svelte';
	const runs = (globalThis.__pkg18_01_runs = (globalThis.__pkg18_01_runs ?? 0) + 1);
	let { a = 'A' + 1, b, c = [1, 2], ...rest } = $props();
	const d = a + '!';
</script>

<p>{a}|{b}|{d}</p><p title={b} id={rest.id}>{rest.x}</p>{#each c as x}<u>{x}</u>{/each}{#if rest.x}<Child v={a} w={b} />{:else}<Child w={d} />{/if}{@html '<em>' + a + '</em>'}<svelte:head><meta content={a}></svelte:head><i>{runs}</i>
