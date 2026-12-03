<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	$effect.pre(() => {
		console.log('init 1.0.1 0');
	});
	onDestroy(() => console.log('teardown 1.0.1 1 ' + (document.getElementById('m1.0.1') !== null)));
	onMount(() => {
		console.log('run 1.0.1 2');
		return () => console.log('teardown 1.0.1 2 ' + (document.getElementById('m1.0.1') !== null));
	});
</script>

{#snippet sn6_0()}<C21 />{/snippet}
{#snippet sn6_1()}<C22 />{/snippet}
<i id="m1.0.1"></i>
<C20 />
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
