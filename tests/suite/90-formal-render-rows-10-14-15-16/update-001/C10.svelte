<script>
	import { getContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C11 from './C11.svelte';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	console.log('got 1.1.0 0 ' + String(getContext('a')));
	console.log('got 1.1.0 1 ' + String(getContext('b')));
	console.log('init 1.1.0 2');
	$effect(() => {
		console.log('run 1.1.0 3');
		return () => console.log('teardown 1.1.0 3 ' + (document.getElementById('m1.1.0') !== null));
	});
</script>

{#snippet sn5_0()}<C12 />{/snippet}
{#snippet sn5_1()}<C13 />{/snippet}
{#snippet sn5_2()}<C14 />{/snippet}
<i id="m1.1.0"></i>
<C11 />
{@render (st.s5 == null ? null : [sn5_0, sn5_1, sn5_2][st.s5])?.()}
