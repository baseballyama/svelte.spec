<script>
	import { onDestroy } from 'svelte';
	import { st } from './state.svelte.js';
	import C15 from './C15.svelte';
	import C16 from './C16.svelte';
	onDestroy(() => console.log('teardown 1.1.0.0 0 ' + (document.getElementById('m1.1.0.0') !== null)));
	console.log('init 1.1.0.0 1');
	console.log('init 1.1.0.0 2');
	$effect(() => {
		console.log('run 1.1.0.0 3');
		return () => console.log('teardown 1.1.0.0 3 ' + (document.getElementById('m1.1.0.0') !== null));
	});
</script>

<i id="m1.1.0.0"></i>
{#if st.s5 === 0}<C15 />{/if}
<C16 />
