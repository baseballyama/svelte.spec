<script>
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	$effect(() => {
		console.log('run 0.1.0 0');
		return () => console.log('teardown 0.1.0 0 ' + (document.getElementById('m0.1.0') !== null));
	});
</script>

{#snippet sn3_0()}<C8 />{/snippet}
{#snippet sn3_1()}<C9 />{/snippet}
{#snippet sn3_2()}<C10 />{/snippet}
<i id="m0.1.0"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
