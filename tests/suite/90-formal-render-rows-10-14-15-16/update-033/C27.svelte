<script>
	import { onDestroy, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.2.1.1.0.1 0');
	});
	setContext('b', 7);
	onDestroy(() => console.log('teardown 0.2.1.1.0.1 2 ' + (document.getElementById('m0.2.1.1.0.1') !== null)));
	$effect(() => {
		console.log('run 0.2.1.1.0.1 3');
		return () => console.log('teardown 0.2.1.1.0.1 3 ' + (document.getElementById('m0.2.1.1.0.1') !== null));
	});
</script>

<i id="m0.2.1.1.0.1"></i>
