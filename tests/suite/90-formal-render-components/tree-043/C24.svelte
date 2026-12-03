<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0 0');
		return () => console.log('teardown 2.1.0 0 ' + (document.getElementById('m2.1.0') !== null));
	});
	$effect.pre(() => {
		console.log('init 2.1.0 1');
	});
	onDestroy(() => console.log('teardown 2.1.0 2 ' + (document.getElementById('m2.1.0') !== null)));
	setContext('c', 5);
	$effect(() => {
		console.log('run 2.1.0 4');
	});
</script>

<i id="m2.1.0"></i>
