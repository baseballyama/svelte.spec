<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	onMount(() => {
		console.log('run 1.1.0.1 0');
		return () => console.log('teardown 1.1.0.1 0 ' + (document.getElementById('m1.1.0.1') !== null));
	});
	$effect(() => {
		console.log('run 1.1.0.1 1');
		return () => console.log('teardown 1.1.0.1 1 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

{#snippet sn5_0()}<C12 />{/snippet}
{#snippet sn5_1()}<C13 />{/snippet}
{#snippet sn5_2()}<C14 />{/snippet}
<i id="m1.1.0.1"></i>
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
<C15 />
