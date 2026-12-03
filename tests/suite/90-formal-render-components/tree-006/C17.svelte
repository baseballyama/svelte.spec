<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1.1.1.0.0 0');
		return () => console.log('teardown 1.1.1.1.0.0 0 ' + (document.getElementById('m1.1.1.1.0.0') !== null));
	});
	setContext('a', 3);
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 2 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
	$effect(() => {
		console.log('run 1.1.1.1.0.0 3');
	});
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 4 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
	onDestroy(() => console.log('teardown 1.1.1.1.0.0 5 ' + (document.getElementById('m1.1.1.1.0.0') !== null)));
</script>

<i id="m1.1.1.1.0.0"></i>
