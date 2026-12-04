<script>
	import { getContext, onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.1.0 0');
		return () => console.log('teardown 0.0.0.1.0 0 ' + (document.getElementById('m0.0.0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.0.0.1.0 1 ' + (document.getElementById('m0.0.0.1.0') !== null)));
	console.log('got 0.0.0.1.0 2 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 0.0.0.1.0 3');
		return () => console.log('teardown 0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.1.0') !== null));
	});
</script>

<i id="m0.0.0.1.0"></i>
