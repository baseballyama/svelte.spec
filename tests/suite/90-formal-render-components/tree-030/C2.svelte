<script>
	import { getContext, onMount, setContext } from 'svelte';
	console.log('init 0.0.0.0 0');
	setContext('a', 1);
	$effect.pre(() => {
		console.log('init 0.0.0.0 2');
	});
	onMount(() => {
		console.log('run 0.0.0.0 3');
		return () => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null));
	});
	console.log('got 0.0.0.0 4 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 0.0.0.0 5');
		return () => console.log('teardown 0.0.0.0 5 ' + (document.getElementById('m0.0.0.0') !== null));
	});
</script>

<i id="m0.0.0.0"></i>
