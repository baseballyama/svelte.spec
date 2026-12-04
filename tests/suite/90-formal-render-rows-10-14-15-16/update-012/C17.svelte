<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.0.0.0 0 ' + (document.getElementById('m0.1.0.0.0') !== null)));
	setContext('c', 9);
	console.log('got 0.1.0.0.0 2 ' + String(getContext('c')));
	setContext('a', 2);
	$effect(() => {
		console.log('run 0.1.0.0.0 4');
		return () => console.log('teardown 0.1.0.0.0 4 ' + (document.getElementById('m0.1.0.0.0') !== null));
	});
</script>

<i id="m0.1.0.0.0"></i>
