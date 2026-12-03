<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.0.0 0 ' + (document.getElementById('m0.1.0.0.0') !== null)));
	console.log('init 0.1.0.0.0 1');
	console.log('got 0.1.0.0.0 2 ' + String(getContext('a')));
	setContext('c', 2);
	onDestroy(() => console.log('teardown 0.1.0.0.0 4 ' + (document.getElementById('m0.1.0.0.0') !== null)));
	$effect(() => {
		console.log('run 0.1.0.0.0 5');
		return () => console.log('teardown 0.1.0.0.0 5 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
