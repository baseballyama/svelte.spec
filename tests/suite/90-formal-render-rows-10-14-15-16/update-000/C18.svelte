<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('init 0.1.1.1.0.0 0');
	setContext('b', 5);
	console.log('got 0.1.1.1.0.0 2 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.1.1.1.0.0 3');
		return () => console.log('teardown 0.1.1.1.0.0 3 ' + (document.getElementById('m0.1.1.1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 0.1.1.1.0.0 4 ' + (document.getElementById('m0.1.1.1.0.0') !== null)));
</script>

<i id="m0.1.1.1.0.0"></i>
