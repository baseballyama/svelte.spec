<script>
	import { setContext } from 'svelte';
	console.log('init 0.0.1.0.0 0');
	setContext('a', 3);
	$effect(() => {
		console.log('run 0.0.1.0.0 2');
		return () => console.log('teardown 0.0.1.0.0 2 ' + (document.getElementById('m0.0.1.0.0') !== null));
	});
</script>

<i id="m0.0.1.0.0"></i>
