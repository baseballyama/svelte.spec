<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	console.log('got 2.0.1.0 0 ' + String(getContext('a')));
	console.log('got 2.0.1.0 1 ' + String(getContext('c')));
	setContext('a', 5);
	onMount(() => {
		console.log('run 2.0.1.0 3');
		return () => console.log('teardown 2.0.1.0 3 ' + (document.getElementById('m2.0.1.0') !== null));
	});
	$effect(() => {
		console.log('run 2.0.1.0 4');
		return () => console.log('teardown 2.0.1.0 4 ' + (document.getElementById('m2.0.1.0') !== null));
	});
</script>

{#snippet sn14_0()}<C29 />{/snippet}
{#snippet sn14_1()}<C30 />{/snippet}
<i id="m2.0.1.0"></i>
{#if st.s13 === 0}<C28 />{/if}
{@render (st.s14 == null ? null : [sn14_0, sn14_1][st.s14])?.()}
