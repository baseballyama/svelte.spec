<script>
	import { getContext, hasContext, onMount } from 'svelte';
	console.log('got 0.0.0.0.0 0 ' + String(getContext('b')));
	console.log('had 0.0.0.0.0 1 ' + hasContext('a'));
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 2');
	});
	$effect(() => {
		console.log('run 0.0.0.0.0 3');
	});
	console.log('had 0.0.0.0.0 4 ' + hasContext('c'));
	onMount(() => {
		console.log('run 0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
