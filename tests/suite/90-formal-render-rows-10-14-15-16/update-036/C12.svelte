<script>
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C16 from './C16.svelte';
	import C20 from './C20.svelte';
	$effect(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn5_0()}<C13 />{/snippet}
{#snippet sn5_1()}<C16 />{/snippet}
{#snippet sn5_2()}<C20 />{/snippet}
<i id="m1.0"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
