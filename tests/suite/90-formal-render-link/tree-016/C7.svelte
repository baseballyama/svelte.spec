<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('init 0.0.0.1.2 0');
	console.log('got 0.0.0.1.2 1 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.0.0.1.2 2 ' + (document.getElementById('m0.0.0.1.2') !== null)));
	onDestroy(() => console.log('teardown 0.0.0.1.2 3 ' + (document.getElementById('m0.0.0.1.2') !== null)));
	$effect(() => {
		console.log('run 0.0.0.1.2 4');
		return () => console.log('teardown 0.0.0.1.2 4 ' + (document.getElementById('m0.0.0.1.2') !== null));
	});
</script>

<i id="m0.0.0.1.2"></i>
