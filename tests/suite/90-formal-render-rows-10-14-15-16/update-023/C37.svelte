<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('a', 2);
	onDestroy(() => console.log('teardown 2.2.1.0.0.2 1 ' + (document.getElementById('m2.2.1.0.0.2') !== null)));
	$effect(() => {
		console.log('run 2.2.1.0.0.2 2');
	});
	onMount(() => {
		console.log('run 2.2.1.0.0.2 3');
		return () => console.log('teardown 2.2.1.0.0.2 3 ' + (document.getElementById('m2.2.1.0.0.2') !== null));
	});
	onMount(() => {
		console.log('run 2.2.1.0.0.2 4');
		return () => console.log('teardown 2.2.1.0.0.2 4 ' + (document.getElementById('m2.2.1.0.0.2') !== null));
	});
</script>

<i id="m2.2.1.0.0.2"></i>
