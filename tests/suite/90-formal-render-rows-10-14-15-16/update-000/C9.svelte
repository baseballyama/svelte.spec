<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	setContext('c', 3);
	onDestroy(() => console.log('teardown 0.0.1.1.0 1 ' + (document.getElementById('m0.0.1.1.0') !== null)));
	console.log('got 0.0.1.1.0 2 ' + String(getContext('b')));
	onMount(() => {
		console.log('run 0.0.1.1.0 3');
		return () => console.log('teardown 0.0.1.1.0 3 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
</script>

<i id="m0.0.1.1.0"></i>
