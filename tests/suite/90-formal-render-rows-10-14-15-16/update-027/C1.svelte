<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	console.log('got 0.0 0 ' + String(getContext('b')));
	console.log('init 0.0 1');
	console.log('got 0.0 2 ' + String(getContext('b')));
	console.log('got 0.0 3 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
</script>

{#snippet sn1_0()}<C2 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
<i id="m0.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<C6 />
