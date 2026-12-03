<script>
	import { getContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	console.log('got 1.1.1.0 0 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 1.1.1.0 1 ' + (document.getElementById('m1.1.1.0') !== null)));
	console.log('got 1.1.1.0 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 1.1.1.0 3');
		return () => console.log('teardown 1.1.1.0 3 ' + (document.getElementById('m1.1.1.0') !== null));
	});
</script>

{#snippet sn6_0()}<C19 />{/snippet}
{#snippet sn6_1()}<C20 />{/snippet}
<i id="m1.1.1.0"></i>
<C18 />
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
