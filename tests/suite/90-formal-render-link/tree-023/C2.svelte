<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('b', 1);
	onDestroy(() => console.log('teardown 0.0.0 1 ' + (document.getElementById('m0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
	setContext('c', 7);
	setContext('a', 3);
</script>

<i id="m0.0.0"></i>
