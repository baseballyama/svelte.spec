<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	onMount(() => {
		console.log('run 2.0.0 0');
	});
	setContext('a', 1);
	console.log('got 2.0.0 2 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2.0.0 3');
		return () => console.log('teardown 2.0.0 3 ' + (document.getElementById('m2.0.0') !== null));
	});
	const alts12 = [C30, C31];
	let D12 = $derived(st.s12 == null ? null : alts12[st.s12]);
</script>

<i id="m2.0.0"></i>
{#if st.s11 === 0}<C29 />{/if}
<D12 />
