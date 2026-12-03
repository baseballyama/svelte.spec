<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.0.1.1.0.0 0 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.1.1.0.0 1');
		return () => console.log('teardown 0.0.1.1.0.0 1 ' + (document.getElementById('m0.0.1.1.0.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 0.0.1.1.0.0 2');
	});
	$effect(() => {
		console.log('run 0.0.1.1.0.0 3');
	});
	onDestroy(() => console.log('teardown 0.0.1.1.0.0 4 ' + (document.getElementById('m0.0.1.1.0.0') !== null)));
</script>

<i id="m0.0.1.1.0.0"></i>
