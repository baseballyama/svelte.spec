<script>
	import { hasContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C15 from './C15.svelte';
	import C18 from './C18.svelte';
	import C19 from './C19.svelte';
	$effect(() => {
		console.log('run 1.0 0');
		return () => console.log('teardown 1.0 0 ' + (document.getElementById('m1.0') !== null));
	});
	console.log('init 1.0 1');
	console.log('had 1.0 2 ' + hasContext('b'));
	const alts5 = [C15, C18, C19];
	let D5 = $derived(st.s5 == null ? null : alts5[st.s5]);
</script>

{#snippet sn3_0()}<C11 />{/snippet}
{#snippet sn3_1()}<C12 />{/snippet}
<i id="m1.0"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1][st.s3])?.()}
<D5 />
