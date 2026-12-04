<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C12 from './C12.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	console.log('init r 1');
	$effect(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
	console.log('got r 3 ' + String(getContext('a')));
	setContext('a', 8);
	const alts3 = [C12, C22, C23];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

{#snippet sn0_0()}<C2 />{/snippet}
{#snippet sn0_1()}<C3 />{/snippet}
{#snippet sn0_2()}<C5 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<D3 />
