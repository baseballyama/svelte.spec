<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C23 from './C23.svelte';
	import C26 from './C26.svelte';
	import C28 from './C28.svelte';
	onMount(() => {
		console.log('run 2.1 0');
	});
	onDestroy(() => console.log('teardown 2.1 1 ' + (document.getElementById('m2.1') !== null)));
	setContext('b', 9);
	onDestroy(() => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null)));
</script>

{#snippet sn7_0()}<C23 />{/snippet}
{#snippet sn7_1()}<C26 />{/snippet}
{#snippet sn7_2()}<C28 />{/snippet}
<i id="m2.1"></i>
<C19 />
{@render (st.s7 == null ? null : [sn7_0, sn7_1, sn7_2][st.s7])?.()}
