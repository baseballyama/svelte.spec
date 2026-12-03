<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 2.1.1.1 0 ' + (document.getElementById('m2.1.1.1') !== null)));
	onMount(() => {
		console.log('run 2.1.1.1 1');
	});
	console.log('init 2.1.1.1 2');
	onMount(() => {
		console.log('run 2.1.1.1 3');
		return () => console.log('teardown 2.1.1.1 3 ' + (document.getElementById('m2.1.1.1') !== null));
	});
	setContext('c', 8);
	$effect(() => {
		console.log('run 2.1.1.1 5');
		return () => console.log('teardown 2.1.1.1 5 ' + (document.getElementById('m2.1.1.1') !== null));
	});
</script>

<i id="m2.1.1.1"></i>
