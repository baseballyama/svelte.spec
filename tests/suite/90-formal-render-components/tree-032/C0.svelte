<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	import C19 from './C19.svelte';
	import C26 from './C26.svelte';
	import C31 from './C31.svelte';
	$effect(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	console.log('got r 1 ' + String(getContext('c')));
	setContext('c', 7);
	console.log('got r 3 ' + String(getContext('a')));
	const alts0 = [C1, C10, C11];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

{#snippet sn8_0()}<C26 />{/snippet}
{#snippet sn8_1()}<C31 />{/snippet}
<i id="mr"></i>
<D0 />
<C19 />
{@render (st.s8 == null ? null : [sn8_0, sn8_1][st.s8])?.()}
