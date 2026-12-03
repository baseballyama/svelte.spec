<script>
	import { setContext } from 'svelte';
	setContext('b', 5);
	$effect.pre(() => {
		console.log('init 1.1.1.0.0.0 1');
	});
	setContext('a', 2);
	console.log('init 1.1.1.0.0.0 3');
	$effect(() => {
		console.log('run 1.1.1.0.0.0 4');
		return () => console.log('teardown 1.1.1.0.0.0 4 ' + (document.getElementById('m1.1.1.0.0.0') !== null));
	});
	$effect(() => {
		console.log('run 1.1.1.0.0.0 5');
		return () => console.log('teardown 1.1.1.0.0.0 5 ' + (document.getElementById('m1.1.1.0.0.0') !== null));
	});
</script>

<i id="m1.1.1.0.0.0"></i>
