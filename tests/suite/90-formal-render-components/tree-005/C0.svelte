<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	console.log('keys r 1 ' + [...getAllContexts().keys()].join(','));
</script>

{#snippet sn2_0()}<C5 />{/snippet}
{#snippet sn2_1()}<C8 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
