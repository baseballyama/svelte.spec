<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 2.2.0.0 0 ' + (document.getElementById('m2.2.0.0') !== null)));
	onDestroy(() => console.log('teardown 2.2.0.0 1 ' + (document.getElementById('m2.2.0.0') !== null)));
	console.log('init 2.2.0.0 2');
	console.log('got 2.2.0.0 3 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 2.2.0.0 4');
		return () => console.log('teardown 2.2.0.0 4 ' + (document.getElementById('m2.2.0.0') !== null));
	});
</script>

<i id="m2.2.0.0"></i>
