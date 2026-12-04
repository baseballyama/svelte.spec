<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.1.0.0.0.1 0 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.1.0.0.0.1 1');
	});
	console.log('got 0.1.0.0.0.1 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.1.0.0.0.1 3 ' + (document.getElementById('m0.1.0.0.0.1') !== null)));
</script>

<i id="m0.1.0.0.0.1"></i>
