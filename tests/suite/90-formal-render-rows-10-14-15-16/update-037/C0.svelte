<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';
	import C15 from './C15.svelte';
	import C22 from './C22.svelte';
	import C36 from './C36.svelte';
	import C39 from './C39.svelte';
	import C45 from './C45.svelte';
	setContext('c', 5);
	setContext('c', 8);
	onMount(() => {
		console.log('run r 2');
	});
	const alts3 = [C10, C15, C22];
	let D3 = $derived(st.s3 == null ? null : alts3[st.s3]);
</script>

{#snippet sn11_0()}<C36 />{/snippet}
{#snippet sn11_1()}<C39 />{/snippet}
{#snippet sn11_2()}<C45 />{/snippet}
<i id="mr"></i>
{#if st.s0 === 0}<C1 />{/if}
<D3 />
{@render (st.s11 == null ? null : [sn11_0, sn11_1, sn11_2][st.s11])?.()}
