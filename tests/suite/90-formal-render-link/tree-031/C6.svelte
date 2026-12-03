<script>
	import { onDestroy, setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.0.0.1 0');
	});
	setContext('b', 9);
	setContext('c', 4);
	$effect(() => {
		console.log('run 1.0.0.1 3');
	});
	onDestroy(() => console.log('teardown 1.0.0.1 4 ' + (document.getElementById('m1.0.0.1') !== null)));
	onDestroy(() => console.log('teardown 1.0.0.1 5 ' + (document.getElementById('m1.0.0.1') !== null)));
</script>

<i id="m1.0.0.1"></i>
