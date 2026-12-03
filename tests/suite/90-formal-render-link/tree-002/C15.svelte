<script>
	import { getContext, onDestroy, onMount, setContext } from 'svelte';
	console.log('got 2.1.0.0 0 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 2.1.0.0 1');
		return () => console.log('teardown 2.1.0.0 1 ' + (document.getElementById('m2.1.0.0') !== null));
	});
	console.log('got 2.1.0.0 2 ' + String(getContext('a')));
	setContext('a', 2);
	onMount(() => {
		console.log('run 2.1.0.0 4');
	});
	onDestroy(() => console.log('teardown 2.1.0.0 5 ' + (document.getElementById('m2.1.0.0') !== null)));
</script>

<i id="m2.1.0.0"></i>
