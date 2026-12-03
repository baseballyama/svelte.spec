<script>
	import { setContext } from 'svelte';
	setContext('b', 2);
	console.log('init 1.1.1.0.1 1');
	$effect(() => {
		console.log('run 1.1.1.0.1 2');
		return () => console.log('teardown 1.1.1.0.1 2 ' + (document.getElementById('m1.1.1.0.1') !== null));
	});
	$effect.pre(() => {
		console.log('init 1.1.1.0.1 3');
	});
</script>

<i id="m1.1.1.0.1"></i>
