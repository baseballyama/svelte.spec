<script>
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C16 from './C16.svelte';
	$effect(() => {
		console.log('run 2.1 0');
		return () => console.log('teardown 2.1 0 ' + (document.getElementById('m2.1') !== null));
	});
</script>

{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C16 />{/snippet}
<i id="m2.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
