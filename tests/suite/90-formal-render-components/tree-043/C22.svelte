<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null)));
	setContext('b', 2);
	console.log('got 2.0.1 2 ' + String(getContext('c')));
	console.log('got 2.0.1 3 ' + String(getContext('b')));
	$effect(() => {
		console.log('run 2.0.1 4');
		return () => console.log('teardown 2.0.1 4 ' + (document.getElementById('m2.0.1') !== null));
	});
</script>

<i id="m2.0.1"></i>
