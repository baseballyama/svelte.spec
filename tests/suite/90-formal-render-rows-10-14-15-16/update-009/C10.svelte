<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 1.0.0 0 ' + String(getContext('a')));
	onDestroy(() => console.log('teardown 1.0.0 1 ' + (document.getElementById('m1.0.0') !== null)));
	setContext('c', 7);
	onMount(() => {
		console.log('run 1.0.0 3');
		return () => console.log('teardown 1.0.0 3 ' + (document.getElementById('m1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.0.0 4 ' + (document.getElementById('m1.0.0') !== null)));
</script>

<i id="m1.0.0"></i>
