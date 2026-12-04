<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.2.1.0.1.0 0');
		return () => console.log('teardown 1.2.1.0.1.0 0 ' + (document.getElementById('m1.2.1.0.1.0') !== null));
	});
	setContext('c', 3);
	console.log('init 1.2.1.0.1.0 2');
	$effect(() => {
		console.log('run 1.2.1.0.1.0 3');
		return () => console.log('teardown 1.2.1.0.1.0 3 ' + (document.getElementById('m1.2.1.0.1.0') !== null));
	});
</script>

<i id="m1.2.1.0.1.0"></i>
