<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('a', 8);
	onDestroy(() => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null)));
	$effect(() => {
		console.log('run 0.0 2');
	});
	console.log('got 0.0 3 ' + String(getContext('a')));
	console.log('init 0.0 4');
	$effect(() => {
		console.log('run 0.0 5');
		return () => console.log('teardown 0.0 5 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
