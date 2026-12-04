<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	onMount(() => {
		console.log('run 0.0.0.0 0');
		return () => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

{#snippet sn2_0()}<C3 />{/snippet}
{#snippet sn2_1()}<C4 />{/snippet}
{#snippet sn3_0()}<C5 />{/snippet}
{#snippet sn3_1()}<C6 />{/snippet}
{#snippet sn3_2()}<C7 />{/snippet}
<i id="m0.0.0.0"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
