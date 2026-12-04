<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('b', 3);
	$effect.pre(() => {
		console.log('init 1.1.1.0.0 1');
	});
	$effect.pre(() => {
		console.log('init 1.1.1.0.0 2');
	});
	onMount(() => {
		console.log('run 1.1.1.0.0 3');
		return () => console.log('teardown 1.1.1.0.0 3 ' + (document.getElementById('m1.1.1.0.0') !== null));
	});
	onDestroy(() => console.log('teardown 1.1.1.0.0 4 ' + (document.getElementById('m1.1.1.0.0') !== null)));
</script>

<i id="m1.1.1.0.0"></i>
