<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('b', 7);
	onMount(() => {
		console.log('run 2.1.0.1.0 1');
	});
	onMount(() => {
		console.log('run 2.1.0.1.0 2');
		return () => console.log('teardown 2.1.0.1.0 2 ' + (document.getElementById('m2.1.0.1.0') !== null));
	});
	onDestroy(() => console.log('teardown 2.1.0.1.0 3 ' + (document.getElementById('m2.1.0.1.0') !== null)));
	onDestroy(() => console.log('teardown 2.1.0.1.0 4 ' + (document.getElementById('m2.1.0.1.0') !== null)));
</script>

<i id="m2.1.0.1.0"></i>
