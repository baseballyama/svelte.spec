<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C19 from './C19.svelte';
	import C20 from './C20.svelte';
	import C21 from './C21.svelte';
	onMount(() => {
		console.log('run 2.2 0');
	});
	console.log('got 2.2 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 2.2 2');
		return () => console.log('teardown 2.2 2 ' + (document.getElementById('m2.2') !== null));
	});
	const alts6 = [C19, C20];
	let D6 = $derived(st.s6 == null ? null : alts6[st.s6]);
</script>

<i id="m2.2"></i>
<D6 />
{#if st.s7 === 0}<C21 />{/if}
