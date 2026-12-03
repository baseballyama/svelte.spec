<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C12 from './C12.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	console.log('got 0.2 0 ' + String(getContext('b')));
	setContext('a', 2);
	console.log('got 0.2 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 0.2 3 ' + (document.getElementById('m0.2') !== null)));
</script>

{#snippet sn4_0()}<C14 />{/snippet}
{#snippet sn4_1()}<C16 />{/snippet}
<i id="m0.2"></i>
<C12 />
{@render (st.s4 == null ? null : [sn4_0, sn4_1][st.s4])?.()}
