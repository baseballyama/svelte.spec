<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('got 0.0.0.2 0 ' + String(getContext('b')));
	setContext('b', 8);
	setContext('b', 7);
	onMount(() => {
		console.log('run 0.0.0.2 3');
		return () => console.log('teardown 0.0.0.2 3 ' + (document.getElementById('m0.0.0.2') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.2 4');
		return () => console.log('teardown 0.0.0.2 4 ' + (document.getElementById('m0.0.0.2') !== null));
	});
</script>

{#snippet sn4_0()}<C13 />{/snippet}
{#snippet sn4_1()}<C14 />{/snippet}
<i id="m0.0.0.2"></i>
<C12 />
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
