<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.0 0');
	});
	setContext('b', 7);
	onMount(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

{#snippet sn2_0()}<C3 />{/snippet}
{#snippet sn2_1()}<C4 />{/snippet}
{#snippet sn2_2()}<C5 />{/snippet}
<i id="m0.0.0.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
{#if st.s3 === 0}<C6 />{/if}
