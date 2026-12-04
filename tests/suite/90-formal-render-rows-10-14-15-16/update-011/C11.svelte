<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 1.1 0 ' + String(getContext('b')));
	setContext('b', 7);
	console.log('got 1.1 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 1.1 3');
	});
	onMount(() => {
		console.log('run 1.1 4');
		return () => console.log('teardown 1.1 4 ' + (document.getElementById('m1.1') !== null));
	});
	onDestroy(() => console.log('teardown 1.1 5 ' + (document.getElementById('m1.1') !== null)));
</script>

<i id="m1.1"></i>
