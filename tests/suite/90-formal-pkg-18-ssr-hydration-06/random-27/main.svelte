<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import * as svelte from 'svelte';
	import Self from './main.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	let { p: p_p, q: p_q } = $props();
	if (run()) run().attempt++;
	setContext('k', p_p);
	const c_z = getContext('z');
	let s_a0 = $state('l');
	let r_r2 = $state();
	if (run()) run().refs.r2 = () => r_r2;
	$effect(() => {
		globalThis.__pkg18_api = { svelte, Self };
	});
	export { s_a0 as a0 };
</script>

<i>{p_p}</i>
<div>
	<i>{c_z}</i>
	<div>
		<b>{s_a0}</b>
		<svelte:boundary onerror={(e) => note('onerror', e)}>
			<C1 />
			{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
		</svelte:boundary>
	</div>
</div>
<C2 q2={s_a0} bind:this={r_r2} />
<p>{'end'}</p>
