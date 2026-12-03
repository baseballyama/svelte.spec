<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	console.log('init 0 0');
	onMount(() => {
		console.log('run 0 1');
		return () => console.log('teardown 0 1 ' + (document.getElementById('m0') !== null));
	});
</script>

{#snippet sn2_0()}<C7 />{/snippet}
{#snippet sn2_1()}<C11 />{/snippet}
{#snippet sn2_2()}<C13 />{/snippet}
<i id="m0"></i>
{#if st.s0 === 0}<C2 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
