<script>
	import { onMount, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C21 from './C21.svelte';
	import C22 from './C22.svelte';
	import C23 from './C23.svelte';
	import C24 from './C24.svelte';
	import C25 from './C25.svelte';
	import C26 from './C26.svelte';
	onMount(() => {
		console.log('run 2.0.0.1 0');
	});
	onMount(() => {
		console.log('run 2.0.0.1 1');
		return () => console.log('teardown 2.0.0.1 1 ' + (document.getElementById('m2.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.0.1 2');
	});
	onMount(() => {
		console.log('run 2.0.0.1 3');
	});
	setContext('a', 8);
	const alts9 = [C21, C22, C23];
	let D9 = $derived(st.s9 == null ? null : alts9[st.s9]);
</script>

{#snippet sn10_0()}<C24 />{/snippet}
{#snippet sn10_1()}<C25 />{/snippet}
{#snippet sn10_2()}<C26 />{/snippet}
<i id="m2.0.0.1"></i>
<D9 />
{@render (st.s10 == null ? null : [sn10_0, sn10_1, sn10_2][st.s10])?.()}
