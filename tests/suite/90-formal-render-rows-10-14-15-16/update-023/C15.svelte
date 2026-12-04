<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 2.0.0.1.0.0 0 ' + String(getContext('a')));
	console.log('got 2.0.0.1.0.0 1 ' + String(getContext('a')));
	setContext('c', 8);
	onMount(() => {
		console.log('run 2.0.0.1.0.0 3');
		return () => console.log('teardown 2.0.0.1.0.0 3 ' + (document.getElementById('m2.0.0.1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 2.0.0.1.0.0 4 ' + (document.getElementById('m2.0.0.1.0.0') !== null)));
</script>

<i id="m2.0.0.1.0.0"></i>
