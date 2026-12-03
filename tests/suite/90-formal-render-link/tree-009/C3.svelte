<script>
	import { onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	$effect.pre(() => {
		console.log('init 1.0 0');
	});
	onDestroy(() => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null)));
	onDestroy(() => console.log('teardown 1.0 2 ' + (document.getElementById('m1.0') !== null)));
	setContext('b', 6);
	$effect(() => {
		console.log('run 1.0 4');
	});
	$effect(() => {
		console.log('run 1.0 5');
		return () => console.log('teardown 1.0 5 ' + (document.getElementById('m1.0') !== null));
	});
</script>

{#snippet sn1_0()}<C4 />{/snippet}
{#snippet sn1_1()}<C5 />{/snippet}
{#snippet sn1_2()}<C8 />{/snippet}
<i id="m1.0"></i>
{@render (st.s1 == null ? null : [sn1_0, sn1_1, sn1_2][st.s1])?.()}
<C9 />
