<script>
	import { getContext, hasContext, onDestroy, onMount } from 'svelte';
	onMount(() => {
		console.log('run 0.0.1.1.0 0');
	});
	onDestroy(() => console.log('teardown 0.0.1.1.0 1 ' + (document.getElementById('m0.0.1.1.0') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.1.1.0 2');
	});
	console.log('got 0.0.1.1.0 3 ' + String(getContext('c')));
	console.log('had 0.0.1.1.0 4 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0.1.1.0 5');
		return () => console.log('teardown 0.0.1.1.0 5 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
</script>

<i id="m0.0.1.1.0"></i>
