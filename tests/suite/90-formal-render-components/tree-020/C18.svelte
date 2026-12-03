<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.2.0.0.1.1 0');
	});
	setContext('c', 1);
	onDestroy(() => console.log('teardown 0.2.0.0.1.1 2 ' + (document.getElementById('m0.2.0.0.1.1') !== null)));
	console.log('init 0.2.0.0.1.1 3');
	console.log('got 0.2.0.0.1.1 4 ' + String(getContext('a')));
</script>

<i id="m0.2.0.0.1.1"></i>
