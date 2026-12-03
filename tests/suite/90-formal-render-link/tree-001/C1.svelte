<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C11 from './C11.svelte';
	onDestroy(() => console.log('teardown 0 0 ' + (document.getElementById('m0') !== null)));
	const alts1 = [C6, C11];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0"></i>
<C2>{#snippet sn0_0()}<C4 />{/snippet}{#snippet sn0_1()}<C5 />{/snippet}</C2>
<D1 />
