<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	console.log('had 1.0.1 0 ' + hasContext('b'));
	console.log('got 1.0.1 1 ' + String(getContext('b')));
	setContext('c', 7);
	onMount(() => {
		console.log('run 1.0.1 3');
		return () => console.log('teardown 1.0.1 3 ' + (document.getElementById('m1.0.1') !== null));
	});
</script>

{#snippet sn4_0()}<C11 />{/snippet}
{#snippet sn4_1()}<C12 />{/snippet}
{#snippet sn4_2()}<C13 />{/snippet}
<i id="m1.0.1"></i>
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
