<script>
	import { getAllContexts, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	import C16 from './C16.svelte';
	onDestroy(() => console.log('teardown 1.1 0 ' + (document.getElementById('m1.1') !== null)));
	console.log('keys 1.1 1 ' + [...getAllContexts().keys()].join(','));
	console.log('init 1.1 2');
	$effect.pre(() => {
		console.log('init 1.1 3');
	});
	$effect(() => {
		console.log('run 1.1 4');
		return () => console.log('teardown 1.1 4 ' + (document.getElementById('m1.1') !== null));
	});
	const alts1 = [C5, C6, C10];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

{#snippet sn3_0()}<C12 />{/snippet}
{#snippet sn3_1()}<C16 />{/snippet}
<i id="m1.1"></i>
<D1 />
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
