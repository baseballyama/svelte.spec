<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	setContext('c', 2);
	$effect(() => {
		console.log('run 0.0.0 2');
	});
	$effect(() => {
		console.log('run 0.0.0 3');
		return () => console.log('teardown 0.0.0 3 ' + (document.getElementById('m0.0.0') !== null));
	});
</script>

<i id="m0.0.0"></i>
