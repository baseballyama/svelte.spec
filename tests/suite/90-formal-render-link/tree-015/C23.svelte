<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 1.1 0');
		return () => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null));
	});
	console.log('init 1.1 1');
</script>

{#snippet sn7_0()}<C24 />{/snippet}
{#snippet sn7_1()}<C25 />{/snippet}
{#snippet sn7_2()}<C26 />{/snippet}
<i id="m1.1"></i>
{@render (st.s7 == null ? null : [sn7_0, sn7_1, sn7_2][st.s7])?.()}
