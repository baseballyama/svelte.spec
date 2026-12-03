<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.1.0 0');
		return () => console.log('teardown 1.0.1.0 0 ' + (document.getElementById('m1.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 1.0.1.0 1');
	});
	console.log('got 1.0.1.0 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 1.0.1.0 3');
	});
	setContext('c', 2);
	onDestroy(() => console.log('teardown 1.0.1.0 5 ' + (document.getElementById('m1.0.1.0') !== null)));
</script>

<i id="m1.0.1.0"></i>
