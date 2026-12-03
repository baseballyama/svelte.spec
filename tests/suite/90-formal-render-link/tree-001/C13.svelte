<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.1.1.0.1 0');
		return () => console.log('teardown 0.1.1.0.1 0 ' + (document.getElementById('m0.1.1.0.1') !== null));
	});
	console.log('init 0.1.1.0.1 1');
	$effect(() => {
		console.log('run 0.1.1.0.1 2');
	});
	setContext('b', 8);
	$effect(() => {
		console.log('run 0.1.1.0.1 4');
	});
	$effect(() => {
		console.log('run 0.1.1.0.1 5');
		return () => console.log('teardown 0.1.1.0.1 5 ' + (document.getElementById('m0.1.1.0.1') !== null));
	});
</script>

<i id="m0.1.1.0.1"></i>
