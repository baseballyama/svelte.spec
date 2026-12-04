<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	setContext('b', 5);
	onDestroy(() => console.log('teardown 1.2.1 1 ' + (document.getElementById('m1.2.1') !== null)));
	console.log('got 1.2.1 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.2.1 3');
	});
</script>

{#snippet sn7_0()}<C25 />{/snippet}
{#snippet sn7_1()}<C26 />{/snippet}
{#snippet sn7_2()}<C27 />{/snippet}
<i id="m1.2.1"></i>
{@render (st.s7 == null ? null : [sn7_0, sn7_1, sn7_2][st.s7])?.()}
