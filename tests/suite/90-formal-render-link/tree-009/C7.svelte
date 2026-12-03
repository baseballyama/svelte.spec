<script>
	import { hasContext, onDestroy, onMount } from 'svelte';
	console.log('had 1.0.0.1.0.1 0 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 1.0.0.1.0.1 1');
	});
	onDestroy(() => console.log('teardown 1.0.0.1.0.1 2 ' + (document.getElementById('m1.0.0.1.0.1') !== null)));
	$effect(() => {
		console.log('run 1.0.0.1.0.1 3');
	});
	onMount(() => {
		console.log('run 1.0.0.1.0.1 4');
		return () => console.log('teardown 1.0.0.1.0.1 4 ' + (document.getElementById('m1.0.0.1.0.1') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.1.0.1 5');
		return () => console.log('teardown 1.0.0.1.0.1 5 ' + (document.getElementById('m1.0.0.1.0.1') !== null));
	});
</script>

<i id="m1.0.0.1.0.1"></i>
