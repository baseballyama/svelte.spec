<script>
	import { getContext, onDestroy } from 'svelte';
	$effect(() => {
		console.log('run 1.1.0.0 0');
	});
	onDestroy(() => console.log('teardown 1.1.0.0 1 ' + (document.getElementById('m1.1.0.0') !== null)));
	console.log('got 1.1.0.0 2 ' + String(getContext('a')));
</script>

<i id="m1.1.0.0"></i>
