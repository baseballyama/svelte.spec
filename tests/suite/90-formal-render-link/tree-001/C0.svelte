<script>
	import { getContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C15 from './C15.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	console.log('got r 1 ' + String(getContext('b')));
	setContext('b', 7);
	const alts7 = [C22, C23];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

{#snippet sn5_0()}<C15 />{/snippet}
{#snippet sn5_1()}<C20 />{/snippet}
{#snippet sn5_2()}<C21 />{/snippet}
<i id="mr"></i>
<C1 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
<D7 />
