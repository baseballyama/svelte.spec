<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	if (run() && [].includes(run().attempt)) throw new Error('root');
	setContext('k', p_q);
	const c_k = getContext('k');
	let s_n = $state(p_p);
	let r_child = $state();
	if (run()) run().refs.child = () => r_child;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_n as n };
</script>

<p>{s_n}</p>
<b>{c_k}</b>
{#each [0] as _}
<C1 v={s_n} bind:this={r_child} />
{/each}
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C2 />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<p>{'end'}</p>
