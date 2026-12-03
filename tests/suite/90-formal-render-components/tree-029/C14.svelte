<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	import C17 from './C17.svelte';
	import C18 from './C18.svelte';
	setContext('a', 8);
	console.log('got 1.1.1.1 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 1.1.1.1 2 ' + (document.getElementById('m1.1.1.1') !== null)));
	onDestroy(() => console.log('teardown 1.1.1.1 3 ' + (document.getElementById('m1.1.1.1') !== null)));
	const alts7 = [C15, C16];
	let D7 = $derived(st.s7 == null ? null : alts7[st.s7]);
</script>

{#snippet sn8_0()}<C17 />{/snippet}
{#snippet sn8_1()}<C18 />{/snippet}
<i id="m1.1.1.1"></i>
<D7 />
{@render (st.s8 == null ? null : [sn8_0, sn8_1][st.s8])?.()}
