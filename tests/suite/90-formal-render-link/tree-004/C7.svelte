<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.0.0.1.0 0 ' + (document.getElementById('m2.0.0.0.1.0') !== null)));
	console.log('got 2.0.0.0.1.0 1 ' + String(getContext('c')));
	$effect(() => {
		console.log('run 2.0.0.0.1.0 2');
	});
	setContext('a', 2);
	onMount(() => {
		console.log('run 2.0.0.0.1.0 4');
		return () => console.log('teardown 2.0.0.0.1.0 4 ' + (document.getElementById('m2.0.0.0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 2.0.0.0.1.0 5 ' + (document.getElementById('m2.0.0.0.1.0') !== null)));
</script>

<i id="m2.0.0.0.1.0"></i>
