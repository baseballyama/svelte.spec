<script>
	import { setContext } from 'svelte';
	setContext('c', 2);
	$effect(() => {
		console.log('run 1.0.1.1 1');
	});
	$effect(() => {
		console.log('run 1.0.1.1 2');
		return () => console.log('teardown 1.0.1.1 2 ' + (document.getElementById('m1.0.1.1') !== null));
	});
</script>

<i id="m1.0.1.1"></i>
