<script>
	import { setContext } from 'svelte';
	setContext('b', 2);
	setContext('c', 6);
	setContext('b', 9);
	console.log('init 0.2.0.0.0 3');
	$effect(() => {
		console.log('run 0.2.0.0.0 4');
		return () => console.log('teardown 0.2.0.0.0 4 ' + (document.getElementById('m0.2.0.0.0') !== null));
	});
</script>

<i id="m0.2.0.0.0"></i>
