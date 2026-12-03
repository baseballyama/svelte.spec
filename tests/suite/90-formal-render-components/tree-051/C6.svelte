<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('c', 6);
	onMount(() => {
		console.log('run 0.0.1.0.1.0 1');
		return () => console.log('teardown 0.0.1.0.1.0 1 ' + (document.getElementById('m0.0.1.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.1.0.1.0 2');
	});
	onDestroy(() => console.log('teardown 0.0.1.0.1.0 3 ' + (document.getElementById('m0.0.1.0.1.0') !== null)));
</script>

<i id="m0.0.1.0.1.0"></i>
