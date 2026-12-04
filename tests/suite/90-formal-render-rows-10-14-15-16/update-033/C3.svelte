<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	setContext('a', 1);
	$effect.pre(() => {
		console.log('init 0.0.0.0.0 1');
	});
	onDestroy(() => console.log('teardown 0.0.0.0.0 2 ' + (document.getElementById('m0.0.0.0.0') !== null)));
	onMount(() => {
		console.log('run 0.0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0.0 3 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.0.0.0.0 4');
	});
	$effect(() => {
		console.log('run 0.0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0.0 5 ' + (document.getElementById('m0.0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0.0"></i>
