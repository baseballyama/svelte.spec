<script>
	import { getContext } from 'svelte';
	console.log('got 0.2.0.1.0 0 ' + String(getContext('c')));
	console.log('got 0.2.0.1.0 1 ' + String(getContext('c')));
	$effect.pre(() => {
		console.log('init 0.2.0.1.0 2');
	});
	$effect.pre(() => {
		console.log('init 0.2.0.1.0 3');
	});
	$effect(() => {
		console.log('run 0.2.0.1.0 4');
		return () => console.log('teardown 0.2.0.1.0 4 ' + (document.getElementById('m0.2.0.1.0') !== null));
	});
</script>

<i id="m0.2.0.1.0"></i>
