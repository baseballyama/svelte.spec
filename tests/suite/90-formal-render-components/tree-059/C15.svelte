<script>
	import { getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.1 0');
	});
	console.log('got 1.0.0.1 1 ' + String(getContext('c')));
	setContext('c', 6);
	setContext('b', 3);
	onMount(() => {
		console.log('run 1.0.0.1 4');
		return () => console.log('teardown 1.0.0.1 4 ' + (document.getElementById('m1.0.0.1') !== null));
	});
	onMount(() => {
		console.log('run 1.0.0.1 5');
		return () => console.log('teardown 1.0.0.1 5 ' + (document.getElementById('m1.0.0.1') !== null));
	});
</script>

<i id="m1.0.0.1"></i>
