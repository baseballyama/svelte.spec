<script>
	import { onDestroy, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C13 from './C13.svelte';
	import C17 from './C17.svelte';
	import C20 from './C20.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	$effect(() => {
		console.log('run r 1');
	});
	onDestroy(() => console.log('teardown r 2 ' + (document.getElementById('mr') !== null)));
	onMount(() => {
		console.log('run r 3');
	});
	const alts0 = [C1, C13];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
{#if st.s5 === 0}<C17 />{/if}
<C20 />
