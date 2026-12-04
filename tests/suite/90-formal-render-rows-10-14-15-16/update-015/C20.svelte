<script>
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C25 from './C25.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	$effect(() => {
		console.log('run 1 0');
	});
	const alts4 = [C21, C25, C28];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

<i id="m1"></i>
<D4 />
{#if st.s7 === 0}<C29 />{/if}
