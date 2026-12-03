<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	$effect(() => {
		console.log('run 1.1.0.1 0');
	});
	onMount(() => {
		console.log('run 1.1.0.1 1');
		return () => console.log('teardown 1.1.0.1 1 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

{#snippet sn5_0()}<C11 />{/snippet}
{#snippet sn5_1()}<C12 />{/snippet}
<i id="m1.1.0.1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1][st.s5])?.()}
<C13 />
