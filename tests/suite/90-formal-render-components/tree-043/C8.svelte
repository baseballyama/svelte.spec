<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C15 from './C15.svelte';
	$effect(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.0 1');
	});
	onMount(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn5_0()}<C11 />{/snippet}
{#snippet sn5_1()}<C12 />{/snippet}
{#snippet sn5_2()}<C15 />{/snippet}
<i id="m1.0"></i>
<C9 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
