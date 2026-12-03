<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	$effect(() => {
		console.log('run 0.0.0 0');
	});
	console.log('had 0.0.0 1 ' + hasContext('a'));
</script>

{#snippet sn2_0()}<C4 />{/snippet}
{#snippet sn2_1()}<C5 />{/snippet}
{#snippet sn2_2()}<C6 />{/snippet}
<i id="m0.0.0"></i>
{#if st.s1 === 0}<C3 />{/if}
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
