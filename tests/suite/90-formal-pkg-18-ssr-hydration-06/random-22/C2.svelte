<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	setContext('k', 'c2');
	if (run() && [0].includes(run().attempt)) throw new Error('x2');
	setContext('h', getContext('k'));
	const c_h = getContext('h');
	const c_z = getContext('z');
	let s_a2 = $state('l');
	let r_r3 = $state();
	if (run()) run().refs.r3 = () => r_r3;
	export { s_a2 as a2 };
</script>

<i>{c_h}</i>
<svelte:boundary onerror={(e) => note('onerror', e)}>
	<C3 q3={s_a2} bind:this={r_r3} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
<div>
	<i>{c_z}</i>
	<svelte:boundary>
		<C5 q5={s_a2} />
		{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
	</svelte:boundary>
</div>
