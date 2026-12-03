<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.0.0.0.1 0 ' + (document.getElementById('m1.1.0.0.0.1') !== null)));
	$effect(() => {
		console.log('run 1.1.0.0.0.1 1');
		return () => console.log('teardown 1.1.0.0.0.1 1 ' + (document.getElementById('m1.1.0.0.0.1') !== null));
	});
	setContext('b', 1);
	$effect(() => {
		console.log('run 1.1.0.0.0.1 3');
		return () => console.log('teardown 1.1.0.0.0.1 3 ' + (document.getElementById('m1.1.0.0.0.1') !== null));
	});
	console.log('got 1.1.0.0.0.1 4 ' + String(getContext('b')));
</script>

<i id="m1.1.0.0.0.1"></i>
