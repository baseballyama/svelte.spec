<script>
	import { getContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.1.1.1 0 ' + (document.getElementById('m0.1.1.1') !== null)));
	console.log('got 0.1.1.1 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 0.1.1.1 2');
	});
	console.log('init 0.1.1.1 3');
</script>

<i id="m0.1.1.1"></i>
