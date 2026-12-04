<script>
	import { onDestroy, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0.0.0.0 0');
		return () => console.log('teardown 0.0.0.0 0 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	setContext('c', 1);
	setContext('a', 3);
	setContext('b', 1);
	onDestroy(() => console.log('teardown 0.0.0.0 4 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
