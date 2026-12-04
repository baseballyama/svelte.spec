<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C15 from './C15.svelte';
	import C20 from './C20.svelte';
	import C24 from './C24.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	onMount(() => {
		console.log('run r 1');
		return () => console.log('teardown r 1 ' + (document.getElementById('mr') !== null));
	});
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C15 />{/snippet}
{#snippet sn0_2()}<C20 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
{#if st.s7 === 0}<C24 />{/if}
