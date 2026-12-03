<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	setContext('b', 2);
	setContext('a', 8);
	$effect.pre(() => {
		console.log('init 0.1.0.0.0.0 2');
	});
	console.log('got 0.1.0.0.0.0 3 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.1.0.0.0.0 4');
		return () => console.log('teardown 0.1.0.0.0.0 4 ' + (document.getElementById('m0.1.0.0.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.0.0.0.0 5 ' + (document.getElementById('m0.1.0.0.0.0') !== null)));
</script>

<i id="m0.1.0.0.0.0"></i>
