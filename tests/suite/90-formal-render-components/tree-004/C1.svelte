<script>
	import { getAllContexts, hasContext, onDestroy, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		console.log('run 0.0 0');
		return () => console.log('teardown 0.0 0 ' + (document.getElementById('m0.0') !== null));
	});
	setContext('a', 9);
	$effect.pre(() => {
		console.log('init 0.0 2');
	});
	console.log('keys 0.0 3 ' + [...getAllContexts().keys()].join(','));
	console.log('had 0.0 4 ' + hasContext('a'));
	onDestroy(() => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null)));
	const alts1 = [C2, C3, C4];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="m0.0"></i>
<D1 />
<C5>{#snippet sn2_0()}<C6 />{/snippet}{#snippet sn2_1()}<C7 />{/snippet}{#snippet sn2_2()}<C8 />{/snippet}</C5>
