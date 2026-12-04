<script>
	import { setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1 0');
	});
	$effect.pre(() => {
		console.log('init 1.0.1 1');
	});
	setContext('b', 6);
	setContext('b', 4);
	console.log('init 1.0.1 4');
	$effect(() => {
		console.log('run 1.0.1 5');
		return () => console.log('teardown 1.0.1 5 ' + (document.getElementById('m1.0.1') !== null));
	});
</script>

<i id="m1.0.1"></i>
