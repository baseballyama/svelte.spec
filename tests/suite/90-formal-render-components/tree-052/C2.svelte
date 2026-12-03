<script>
	import { getContext } from 'svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('b')));
	console.log('init 0.0.0.0 1');
	$effect(() => {
		console.log('run 0.0.0.0 2');
		return () => console.log('teardown 0.0.0.0 2 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	$effect(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
