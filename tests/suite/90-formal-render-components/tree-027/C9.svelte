<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.1.0.0 0 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.1.0.0 1');
	});
	onDestroy(() => console.log('teardown 0.1.0.0 2 ' + (document.getElementById('m0.1.0.0') !== null)));
</script>

<i id="m0.1.0.0"></i>
