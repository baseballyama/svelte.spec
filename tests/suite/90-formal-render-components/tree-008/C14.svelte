<script>
	import { onDestroy, setContext } from 'svelte';
	setContext('a', 3);
	onDestroy(() => console.log('teardown 1.0.0.0.0 1 ' + (document.getElementById('m1.0.0.0.0') !== null)));
	$effect(() => {
		console.log('run 1.0.0.0.0 2');
		return () => console.log('teardown 1.0.0.0.0 2 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0"></i>
