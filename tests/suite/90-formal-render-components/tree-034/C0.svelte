<script>
	import { getContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C9 from './C9.svelte';
	import C16 from './C16.svelte';
	import C19 from './C19.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	console.log('got r 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run r 2');
	});
	onMount(() => {
		console.log('run r 3');
		return () => console.log('teardown r 3 ' + (document.getElementById('mr') !== null));
	});
	onMount(() => {
		console.log('run r 4');
		return () => console.log('teardown r 4 ' + (document.getElementById('mr') !== null));
	});
	const alts0 = [C1, C9];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
{#if st.s8 === 0}<C16 />{/if}
{#if st.s9 === 0}<C19 />{/if}
