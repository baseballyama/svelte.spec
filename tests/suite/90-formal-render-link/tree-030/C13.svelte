<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	onDestroy(() => console.log('teardown 1.1.1 0 ' + (document.getElementById('m1.1.1') !== null)));
	onMount(() => {
		console.log('run 1.1.1 1');
		return () => console.log('teardown 1.1.1 1 ' + (document.getElementById('m1.1.1') !== null));
	});
	setContext('c', 1);
</script>

{#snippet sn6_0()}<C14 />{/snippet}
{#snippet sn6_1()}<C15 />{/snippet}
<i id="m1.1.1"></i>
{@render (st.s6 == null ? null : [sn6_0, sn6_1][st.s6])?.()}
