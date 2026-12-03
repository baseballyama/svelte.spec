<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	console.log('had 0.0.0.0.0.1 0 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.0.0.0.0.1 1 ' + (document.getElementById('m0.0.0.0.0.1') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.0.0.0.1 2');
	});
	onMount(() => {
		console.log('run 0.0.0.0.0.1 3');
		return () => console.log('teardown 0.0.0.0.0.1 3 ' + (document.getElementById('m0.0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.0.1"></i>
