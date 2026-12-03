<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('c', 6);
	onDestroy(() => console.log('teardown 2.0.1.0 1 ' + (document.getElementById('m2.0.1.0') !== null)));
	setContext('a', 7);
	onMount(() => {
		console.log('run 2.0.1.0 3');
		return () => console.log('teardown 2.0.1.0 3 ' + (document.getElementById('m2.0.1.0') !== null));
	});
</script>

<i id="m2.0.1.0"></i>
