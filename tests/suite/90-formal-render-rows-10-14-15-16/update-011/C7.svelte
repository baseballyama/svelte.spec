<script>
	import { getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0.2 0');
	});
	console.log('got 1.0.0.0.2 1 ' + String(getContext('c')));
	onMount(() => {
		console.log('run 1.0.0.0.2 2');
		return () => console.log('teardown 1.0.0.0.2 2 ' + (document.getElementById('m1.0.0.0.2') !== null));
	});
	setContext('b', 3);
	setContext('a', 9);
	onMount(() => {
		console.log('run 1.0.0.0.2 5');
		return () => console.log('teardown 1.0.0.0.2 5 ' + (document.getElementById('m1.0.0.0.2') !== null));
	});
</script>

<i id="m1.0.0.0.2"></i>
