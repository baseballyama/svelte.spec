<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	console.log('got 0.0.2 0 ' + String(getContext('b')));
	console.log('got 0.0.2 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.0.2 2');
	});
	setContext('c', 6);
	console.log('init 0.0.2 4');
	onMount(() => {
		console.log('run 0.0.2 5');
		return () => console.log('teardown 0.0.2 5 ' + (document.getElementById('m0.0.2') !== null));
	});
</script>

{#snippet sn2_0()}<C8 />{/snippet}
{#snippet sn2_1()}<C9 />{/snippet}
{#snippet sn2_2()}<C10 />{/snippet}
<i id="m0.0.2"></i>
{@render (st.s2 == null ? null : [sn2_0, sn2_1, sn2_2][st.s2])?.()}
<C11 />
