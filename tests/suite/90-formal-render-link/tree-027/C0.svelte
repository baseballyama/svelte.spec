<script>
	import { hasContext, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	console.log('had r 1 ' + hasContext('b'));
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
	const alts1 = [C2, C3];
	let D1 = $derived(st.s1 == null ? null : alts1[st.s1]);
</script>

<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<D1 />
<C4 />
