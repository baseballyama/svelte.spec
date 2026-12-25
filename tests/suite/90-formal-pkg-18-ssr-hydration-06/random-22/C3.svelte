<script>
	import { getContext, setContext } from 'svelte';
	import { note, run, show } from './h.js';
	import C4 from './C4.svelte';
	let { q3: p_q3 } = $props();
	if (run() && [0,1].includes(run().attempt)) throw new Error('x3');
	setContext('h', getContext('k'));
	const c_k = getContext('k');
	let s_a3 = $state(c_k);
	export { s_a3 as a3 };
</script>

<i>{'w'}</i>
<svelte:boundary>
	<C4 q4={c_k} />
	{#snippet failed(e)}{note('failed', e)}<em>failed {show(e)}</em>{/snippet}
</svelte:boundary>
