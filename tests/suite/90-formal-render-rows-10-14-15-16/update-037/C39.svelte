<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C40 from './C40.svelte';
	import C43 from './C43.svelte';
	import C44 from './C44.svelte';
	console.log('init 2.1 0');
	console.log('got 2.1 1 ' + String(getContext('c')));
	setContext('c', 7);
	onMount(() => {
		console.log('run 2.1 3');
		return () => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null));
	});
	onDestroy(() => console.log('teardown 2.1 4 ' + (document.getElementById('m2.1') !== null)));
</script>

{#snippet sn12_0()}<C43 />{/snippet}
{#snippet sn12_1()}<C44 />{/snippet}
<i id="m2.1"></i>
<C40 />
{@render (st.s12 == null ? null : [sn12_0, sn12_1][st.s12])?.()}
