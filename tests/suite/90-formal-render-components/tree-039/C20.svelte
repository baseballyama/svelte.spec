<script>
	import { getAllContexts } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C27 from './C27.svelte';
	import C31 from './C31.svelte';
	console.log('keys 2.0 0 ' + [...getAllContexts().keys()].join(','));
	$effect(() => {
		console.log('run 2.0 1');
		return () => console.log('teardown 2.0 1 ' + (document.getElementById('m2.0') !== null));
	});
</script>

{#snippet sn9_0()}<C21 />{/snippet}
{#snippet sn9_1()}<C22 />{/snippet}
{#snippet sn12_0()}<C27 />{/snippet}
{#snippet sn12_1()}<C31 />{/snippet}
<i id="m2.0"></i>
{@render (st.s9 == null ? null : [sn9_0, sn9_1][st.s9])?.()}
{@render (st.s12 == null ? null : [sn12_0, sn12_1][st.s12])?.()}
