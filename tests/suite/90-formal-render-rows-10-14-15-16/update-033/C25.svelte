<script>
	import { st } from './state.svelte.js';
	import C26 from './C26.svelte';
	import C27 from './C27.svelte';
	import C28 from './C28.svelte';
	import C29 from './C29.svelte';
	import C30 from './C30.svelte';
	import C31 from './C31.svelte';
	$effect.pre(() => {
		console.log('init 0.2.1.1 0');
	});
	$effect(() => {
		console.log('run 0.2.1.1 1');
		return () => console.log('teardown 0.2.1.1 1 ' + (document.getElementById('m0.2.1.1') !== null));
	});
	const alts10 = [C29, C30, C31];
	let D10 = $derived(st.s10 == null ? null : alts10[st.s10]);
</script>

{#snippet sn9_0()}<C26 />{/snippet}
{#snippet sn9_1()}<C27 />{/snippet}
{#snippet sn9_2()}<C28 />{/snippet}
<i id="m0.2.1.1"></i>
{@render (st.s9 == null ? null : [sn9_0, sn9_1, sn9_2][st.s9])?.()}
<D10 />
