<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.0.0.1.0 0');
		return () => console.log('teardown 0.0.0.1.0 0 ' + (document.getElementById('m0.0.0.1.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.1.0 1');
	});
	setContext('a', 9);
	onDestroy(() => console.log('teardown 0.0.0.1.0 3 ' + (document.getElementById('m0.0.0.1.0') !== null)));
</script>

<i id="m0.0.0.1.0"></i>
