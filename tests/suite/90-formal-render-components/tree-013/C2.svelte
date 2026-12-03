<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	console.log('had 1 0 ' + hasContext('b'));
	$effect(() => {
		console.log('run 1 1');
	});
	console.log('init 1 2');
	setContext('a', 4);
	onMount(() => {
		console.log('run 1 4');
	});
	const alts2 = [C7, C8];
	let D2 = $derived(st.s2 == null ? null : alts2[st.s2]);
</script>

{#snippet sn0_0()}<C3 />{/snippet}
{#snippet sn0_1()}<C6 />{/snippet}
<i id="m1"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
<D2 />
