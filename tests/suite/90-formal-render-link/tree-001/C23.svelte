<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C24 from './C24.svelte';
	import C26 from './C26.svelte';
	import C28 from './C28.svelte';
	import C32 from './C32.svelte';
	import C33 from './C33.svelte';
	$effect(() => {
		console.log('run 2.1 0');
		return () => console.log('teardown 2.1 0 ' + (document.getElementById('m2.1') !== null));
	});
	setContext('b', 9);
	setContext('a', 5);
	onMount(() => {
		console.log('run 2.1 3');
		return () => console.log('teardown 2.1 3 ' + (document.getElementById('m2.1') !== null));
	});
</script>

{#snippet sn8_0()}<C24 />{/snippet}
{#snippet sn8_1()}<C26 />{/snippet}
{#snippet sn9_0()}<C28 />{/snippet}
{#snippet sn9_1()}<C32 />{/snippet}
{#snippet sn9_2()}<C33 />{/snippet}
<i id="m2.1"></i>
{@render (st.s8 == null ? null : [sn8_0, sn8_1][st.s8])?.()}
{@render (st.s9 == null ? null : [sn9_0, sn9_1, sn9_2][st.s9])?.()}
