<script>
	import { onDestroy, onMount } from 'svelte';
	import C7 from './C7.svelte';
	$effect.pre(() => {
		console.log('init 0.0.1 0');
	});
	console.log('init 0.0.1 1');
	onMount(() => {
		console.log('run 0.0.1 2');
		return () => console.log('teardown 0.0.1 2 ' + (document.getElementById('m0.0.1') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.1 3 ' + (document.getElementById('m0.0.1') !== null)));
</script>

<i id="m0.0.1"></i>
<C7 />
