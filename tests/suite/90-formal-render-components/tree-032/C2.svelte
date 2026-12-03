<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 0.0.0 0 ' + (document.getElementById('m0.0.0') !== null)));
	$effect.pre(() => {
		console.log('init 0.0.0 1');
	});
	onMount(() => {
		console.log('run 0.0.0 2');
		return () => console.log('teardown 0.0.0 2 ' + (document.getElementById('m0.0.0') !== null));
	});
	setContext('b', 2);
	$effect.pre(() => {
		console.log('init 0.0.0 4');
	});
</script>

<i id="m0.0.0"></i>
