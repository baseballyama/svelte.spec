<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('init 0.1.0.2 0');
	setContext('a', 6);
	onMount(() => {
		console.log('run 0.1.0.2 2');
		return () => console.log('teardown 0.1.0.2 2 ' + (document.getElementById('m0.1.0.2') !== null));
	});
	setContext('c', 7);
	$effect.pre(() => {
		console.log('init 0.1.0.2 4');
	});
	onDestroy(() => console.log('teardown 0.1.0.2 5 ' + (document.getElementById('m0.1.0.2') !== null)));
</script>

{#snippet sn3_0()}<C9 />{/snippet}
{#snippet sn3_1()}<C10 />{/snippet}
{#snippet sn3_2()}<C11 />{/snippet}
{#snippet sn4_0()}<C12 />{/snippet}
{#snippet sn4_1()}<C13 />{/snippet}
{#snippet sn4_2()}<C14 />{/snippet}
<i id="m0.1.0.2"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
{@render (st.s4 == null ? null : [sn4_0, sn4_1, sn4_2][st.s4])?.()}
