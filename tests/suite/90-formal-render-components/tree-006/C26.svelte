<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	onMount(() => {
		console.log('run 2.1 0');
		return () => console.log('teardown 2.1 0 ' + (document.getElementById('m2.1') !== null));
	});
	onMount(() => {
		console.log('run 2.1 1');
		return () => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null));
	});
</script>

{#snippet sn9_0()}<C27 />{/snippet}
{#snippet sn9_1()}<C28 />{/snippet}
<i id="m2.1"></i>
{@render (st.s9 == null ? null : [sn9_0, sn9_1][st.s9])?.()}
