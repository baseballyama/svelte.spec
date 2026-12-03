<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.0.0.0.1 0 ' + (document.getElementById('m2.0.0.0.0.1') !== null)));
	setContext('c', 8);
	console.log('init 2.0.0.0.0.1 2');
	$effect(() => {
		console.log('run 2.0.0.0.0.1 3');
		return () => console.log('teardown 2.0.0.0.0.1 3 ' + (document.getElementById('m2.0.0.0.0.1') !== null));
	});
</script>

<i id="m2.0.0.0.0.1"></i>
