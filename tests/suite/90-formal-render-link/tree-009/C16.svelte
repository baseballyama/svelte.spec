<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	$effect(() => {
		console.log('run 2.0.1 0');
		return () => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1 1');
		return () => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1 2');
		return () => console.log('teardown 2.0.1 2 ' + (document.getElementById('m2.0.1') !== null));
	});
	console.log('init 2.0.1 3');
	onDestroy(() => console.log('teardown 2.0.1 4 ' + (document.getElementById('m2.0.1') !== null)));
</script>

{#snippet sn5_0()}<C18 />{/snippet}
{#snippet sn5_1()}<C19 />{/snippet}
{#snippet sn5_2()}<C20 />{/snippet}
<i id="m2.0.1"></i>
<C17 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
