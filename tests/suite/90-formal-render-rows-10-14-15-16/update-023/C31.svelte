<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C32 from './C32.svelte';
	import C34 from './C34.svelte';
	import C38 from './C38.svelte';
	onDestroy(() => console.log('teardown 2.2 0 ' + (document.getElementById('m2.2') !== null)));
	console.log('got 2.2 1 ' + String(getContext('b')));
	setContext('b', 7);
	onMount(() => {
		console.log('run 2.2 3');
	});
	console.log('got 2.2 4 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 2.2 5');
		return () => console.log('teardown 2.2 5 ' + (document.getElementById('m2.2') !== null));
	});
</script>

{#snippet sn13_0()}<C34 />{/snippet}
{#snippet sn13_1()}<C38 />{/snippet}
<i id="m2.2"></i>
{#if st.s12 === 0}<C32 />{/if}
{@render (st.s13 == null ? null : [sn13_0, sn13_1][st.s13])?.()}
