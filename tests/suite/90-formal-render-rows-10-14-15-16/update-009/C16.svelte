<script>
	import { onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 1.1.0.0.1 0 ' + (document.getElementById('m1.1.0.0.1') !== null)));
	setContext('c', 3);
	setContext('a', 3);
	$effect(() => {
		console.log('run 1.1.0.0.1 3');
		return () => console.log('teardown 1.1.0.0.1 3 ' + (document.getElementById('m1.1.0.0.1') !== null));
	});
</script>

<i id="m1.1.0.0.1"></i>
