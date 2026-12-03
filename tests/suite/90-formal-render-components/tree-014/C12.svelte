<script>
	import { getContext, onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 0.1.0.0 0');
	});
	$effect(() => {
		console.log('run 0.1.0.0 1');
		return () => console.log('teardown 0.1.0.0 1 ' + (document.getElementById('m0.1.0.0') !== null));
	});
	console.log('got 0.1.0.0 2 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null)));
	console.log('init 0.1.0.0 4');
</script>

<i id="m0.1.0.0"></i>
