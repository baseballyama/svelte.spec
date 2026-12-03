<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	onMount(() => {
		console.log('run r 0');
	});
	setContext('c', 7);
	onMount(() => {
		console.log('run r 2');
	});
</script>

{#snippet sn0_0()}<C1 />{/snippet}
{#snippet sn0_1()}<C2 />{/snippet}
<i id="mr"></i>
{@render (st.s0 == null ? null : [sn0_0, sn0_1][st.s0])?.()}
