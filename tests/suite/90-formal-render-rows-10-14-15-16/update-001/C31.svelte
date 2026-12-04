<script>
	import { setContext } from 'svelte';
	setContext('b', 6);
	$effect(() => {
		console.log('run 2.1.0.1.2 1');
	});
	setContext('c', 3);
	$effect(() => {
		console.log('run 2.1.0.1.2 3');
		return () => console.log('teardown 2.1.0.1.2 3 ' + (document.getElementById('m2.1.0.1.2') !== null));
	});
</script>

<i id="m2.1.0.1.2"></i>
