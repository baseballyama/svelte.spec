<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	import C18 from './C18.svelte';
	import C33 from './C33.svelte';
	$effect(() => {
		console.log('run r 0');
	});
	onMount(() => {
		console.log('run r 1');
	});
	setContext('b', 3);
	setContext('a', 9);
	const alts4 = [C16, C18, C33];
	let D4 = $derived(st.s4 == null ? null : alts4[st.s4]);
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C6 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
<C14 />
<D4 />
