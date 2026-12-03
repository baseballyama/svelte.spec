<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C18 from './C18.svelte';
	import C22 from './C22.svelte';
	import C26 from './C26.svelte';
	console.log('got 1.0 0 ' + String(getContext('b')));
	console.log('got 1.0 1 ' + String(getContext('a')));
	setContext('b', 9);
	onMount(() => {
		console.log('run 1.0 3');
		return () => console.log('teardown 1.0 3 ' + (document.getElementById('m1.0') !== null));
	});
	const alts6 = [C15, C18];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

{#snippet sn9_0()}<C22 />{/snippet}
{#snippet sn9_1()}<C26 />{/snippet}
<i id="m1.0"></i>
<D6 />
{@render (st.s9 == null ? null : [sn9_0, sn9_1][st.s9])?.()}
