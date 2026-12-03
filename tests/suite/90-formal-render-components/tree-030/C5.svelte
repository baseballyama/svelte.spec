<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.0.0.1.0.1 0');
	});
	$effect(() => {
		console.log('run 0.0.0.1.0.1 1');
	});
	setContext('c', 1);
	console.log('got 0.0.0.1.0.1 3 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.0.0.1.0.1 4 ' + (document.getElementById('m0.0.0.1.0.1') !== null)));
</script>

<i id="m0.0.0.1.0.1"></i>
