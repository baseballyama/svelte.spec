<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	console.log('init 1.0.1.0.0 0');
	console.log('init 1.0.1.0.0 1');
	onMount(() => {
		console.log('run 1.0.1.0.0 2');
		return () => console.log('teardown 1.0.1.0.0 2 ' + (document.getElementById('m1.0.1.0.0') !== null));
	});
	setContext('a', 7);
	onDestroy(() => console.log('teardown 1.0.1.0.0 4 ' + (document.getElementById('m1.0.1.0.0') !== null)));
</script>

<i id="m1.0.1.0.0"></i>
