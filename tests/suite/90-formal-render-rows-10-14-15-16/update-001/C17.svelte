<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.2.0.0 0 ' + (document.getElementById('m1.1.2.0.0') !== null)));
	setContext('b', 3);
	console.log('got 1.1.2.0.0 2 ' + String(getContext('c')));
	$effect.pre(() => {
		console.log('init 1.1.2.0.0 3');
	});
	$effect(() => {
		console.log('run 1.1.2.0.0 4');
		return () => console.log('teardown 1.1.2.0.0 4 ' + (document.getElementById('m1.1.2.0.0') !== null));
	});
</script>

<i id="m1.1.2.0.0"></i>
