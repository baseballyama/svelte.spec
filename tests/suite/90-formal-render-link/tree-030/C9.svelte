<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	console.log('got 1.1.0.0 0 ' + String(getContext('b')));
	setContext('c', 4);
	onMount(() => {
		console.log('run 1.1.0.0 2');
		return () => console.log('teardown 1.1.0.0 2 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

{#snippet sn4_0()}<C10 />{/snippet}
{#snippet sn4_1()}<C11 />{/snippet}
<i id="m1.1.0.0"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
{#if st.s5 === 0}<C12 />{/if}
