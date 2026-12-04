<script>
	import { getContext, onMount, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.2.1.0.1 0');
	});
	console.log('got 1.2.1.0.1 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 1.2.1.0.1 2');
	});
	onMount(() => {
		console.log('run 1.2.1.0.1 3');
		return () => console.log('teardown 1.2.1.0.1 3 ' + (document.getElementById('m1.2.1.0.1') !== null));
	});
	setContext('b', 7);
</script>

<i id="m1.2.1.0.1"></i>
