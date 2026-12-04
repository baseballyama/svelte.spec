<script>
	import { getAllContexts, onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C11 from './C11.svelte';
	import C20 from './C20.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	console.log('init r 1');
	onMount(() => {
		console.log('run r 2');
		return () => console.log('teardown r 2 ' + (document.getElementById('mr') !== null));
	});
	console.log('keys r 3 ' + [...getAllContexts().keys()].join(','));
	onMount(() => {
		console.log('run r 4');
	});
	const alts0 = [C1, C11, C20];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

<i id="mr"></i>
<D0 />
