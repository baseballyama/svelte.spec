<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { st } from './state.svelte.js';
	import C13 from './C13.svelte';
	import C14 from './C14.svelte';
	import C16 from './C16.svelte';
	$effect(() => {
		console.log('run 2 0');
		return () => console.log('teardown 2 0 ' + (document.getElementById('m2') !== null));
	});
	console.log('had 2 1 ' + hasContext('b'));
	setContext('b', 6);
	console.log('got 2 3 ' + String(getContext('c')));
	console.log('init 2 4');
</script>

{#snippet sn3_0()}<C13 />{/snippet}
{#snippet sn3_1()}<C14 />{/snippet}
{#snippet sn3_2()}<C16 />{/snippet}
<i id="m2"></i>
{@render (st.s3 == null ? null : [sn3_0, sn3_1, sn3_2][st.s3])?.()}
