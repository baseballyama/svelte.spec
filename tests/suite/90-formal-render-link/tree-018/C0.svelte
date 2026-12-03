<script>
	import { onMount } from 'svelte';
	import { st } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C9 from './C9.svelte';
	import C16 from './C16.svelte';
	onMount(() => {
		console.log('run r 0');
		return () => console.log('teardown r 0 ' + (document.getElementById('mr') !== null));
	});
	console.log('init r 1');
	const alts0 = [C1, C2];
	let D0 = $derived(st.s0 == null ? null : alts0[st.s0]);
</script>

{#snippet sn1_0()}<C3 />{/snippet}
{#snippet sn1_1()}<C9 />{/snippet}
<i id="mr"></i>
<D0 />
{@render (st.s1 == null ? null : [sn1_0, sn1_1][st.s1])?.()}
<C16 />
