<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C25 from './C25.svelte';
	console.log('got 2.0 0 ' + String(getContext('c')));
	setContext('a', 7);
	console.log('got 2.0 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 2.0 3 ' + (document.getElementById('m2.0') !== null)));
</script>

{#snippet sn8_0()}<C22 />{/snippet}
{#snippet sn8_1()}<C25 />{/snippet}
<i id="m2.0"></i>
<C21 />
{@render (st.s8 == null ? null : [sn8_0, sn8_1][st.s8])?.()}
