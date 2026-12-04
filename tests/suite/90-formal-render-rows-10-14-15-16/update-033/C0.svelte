<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C14 from './C14.svelte';
	import C21 from './C21.svelte';
	import C35 from './C35.svelte';
	import C40 from './C40.svelte';
	import C47 from './C47.svelte';
	import C49 from './C49.svelte';
	console.log('got r 0 ' + String(getContext('b')));
	console.log('init r 1');
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
	console.log('had r 3 ' + hasContext('a'));
	console.log('had r 4 ' + hasContext('a'));
	const alts12 = [C35, C40, C47];
	let D12 = $derived(st.s12 == null ? null : alts12[st.s12]);
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C14 />{/snippet}
{#snippet sn0_2()}<C21 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1, sn0_2][st.s0])?.()}
<D12 />
<C49 />
