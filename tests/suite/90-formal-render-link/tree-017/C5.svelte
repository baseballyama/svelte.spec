<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	$effect(() => {
		console.log('run 0.1 0');
	});
	$effect.pre(() => {
		console.log('init 0.1 1');
	});
	onMount(() => {
		console.log('run 0.1 2');
		return () => console.log('teardown 0.1 2 ' + (document.getElementById('m0.1') !== null));
	});
</script>

{#snippet sn3_0()}<C6 />{/snippet}
{#snippet sn3_1()}<C7 />{/snippet}
{#snippet sn3_2()}<C8 />{/snippet}
<i id="m0.1"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
<C10 />
