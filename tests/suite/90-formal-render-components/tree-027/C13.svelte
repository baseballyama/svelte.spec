<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.0.0.0 0');
	});
	$effect(() => {
		console.log('run 1.1.0.0.0.0 1');
	});
	setContext('c', 7);
	console.log('got 1.1.0.0.0.0 3 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.1.0.0.0.0 4 ' + (document.getElementById('m1.1.0.0.0.0') !== null)));
	onDestroy(() => console.log('teardown 1.1.0.0.0.0 5 ' + (document.getElementById('m1.1.0.0.0.0') !== null)));
</script>

<i id="m1.1.0.0.0.0"></i>
