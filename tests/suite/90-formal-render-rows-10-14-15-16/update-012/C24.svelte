<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C28 from './C28.svelte';
	import C30 from './C30.svelte';
	setContext('a', 1);
	console.log('got 1.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.0 2');
		return () => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn8_0()}<C26 />{/snippet}
{#snippet sn8_1()}<C28 />{/snippet}
{#snippet sn8_2()}<C30 />{/snippet}
<i id="m1.0"></i>
<C25 />
{@render (st.s8 == null ? null : [sn8_0, sn8_1, sn8_2][st.s8])?.()}
