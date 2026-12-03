<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	setContext('a', 5);
	console.log('init 0.1 1');
	console.log('got 0.1 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1 3 ' + (document.getElementById('m0.1') !== null)));
	const alts1 = [C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.1"></i>
<D1 />
{#if st.s2 === 0}<C5 />{/if}
