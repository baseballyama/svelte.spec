<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	setContext('a', 7);
	console.log('got 1.1.0.1 1 ' + String(getContext('a')));
	setContext('b', 2);
	setContext('b', 6);
	onMount(() => {
		console.log('run 1.1.0.1 4');
		return () => console.log('teardown 1.1.0.1 4 ' + (document.getElementById('m1.1.0.1') !== null));
	});
</script>

{#snippet sn2_0()}<C8 />{/snippet}
{#snippet sn2_1()}<C9 />{/snippet}
<i id="m1.1.0.1"></i>
<C7 />
{@render (st.s2 == null ? null : [sn2_0, sn2_1][st.s2])?.()}
