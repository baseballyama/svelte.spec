<script>
	import { setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.2.0.0.1.0 0');
	});
	setContext('a', 5);
	$effect(() => {
		console.log('run 1.2.0.0.1.0 2');
		return () => console.log('teardown 1.2.0.0.1.0 2 ' + (document.getElementById('m1.2.0.0.1.0') !== null));
	});
</script>

<i id="m1.2.0.0.1.0"></i>
