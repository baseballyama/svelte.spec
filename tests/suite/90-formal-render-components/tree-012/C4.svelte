<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.0.0.1.0 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.0.0.1.0 1');
	});
	console.log('init 0.0.0.1.0 2');
	onDestroy(() => console.log('teardown 0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.1.0') !== null)));
</script>

<i id="m0.0.0.1.0"></i>
