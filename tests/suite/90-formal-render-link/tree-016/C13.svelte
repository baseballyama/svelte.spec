<script>
	import { onDestroy, onMount } from 'svelte';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	$effect.pre(() => {
		console.log('init 0.1.0 0');
	});
	onMount(() => {
		console.log('run 0.1.0 1');
		return () => console.log('teardown 0.1.0 1 ' + (document.getElementById('m0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0 2 ' + (document.getElementById('m0.1.0') !== null)));
	$effect(() => {
		console.log('run 0.1.0 3');
		return () => console.log('teardown 0.1.0 3 ' + (document.getElementById('m0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0 4 ' + (document.getElementById('m0.1.0') !== null)));
</script>

<i id="m0.1.0"></i>
<C14 />
<C15 />
