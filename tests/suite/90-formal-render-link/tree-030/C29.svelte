<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	import C32 from './C32.svelte';
	onMount(() => {
		console.log('run 2.0.1.1 0');
		return () => console.log('teardown 2.0.1.1 0 ' + (document.getElementById('m2.0.1.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1.1 1');
	});
	setContext('c', 8);
	onDestroy(() => console.log('teardown 2.0.1.1 3 ' + (document.getElementById('m2.0.1.1') !== null)));
	onDestroy(() => console.log('teardown 2.0.1.1 4 ' + (document.getElementById('m2.0.1.1') !== null)));
</script>

{#snippet sn12_0()}<C30 />{/snippet}
{#snippet sn12_1()}<C31 />{/snippet}
<i id="m2.0.1.1"></i>
{@render (st.s12 == null ? null : [sn12_0, sn12_1][st.s12])?.()}
<C32 />
