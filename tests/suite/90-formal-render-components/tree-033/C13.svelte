<script>
	import { getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.1.0.1.1 0');
		return () => console.log('teardown 1.1.0.1.1 0 ' + (document.getElementById('m1.1.0.1.1') !== null));
	});
	console.log('init 1.1.0.1.1 1');
	onMount(() => {
		console.log('run 1.1.0.1.1 2');
	});
	setContext('c', 8);
	console.log('got 1.1.0.1.1 4 ' + String(getContext('a')));
</script>

<i id="m1.1.0.1.1"></i>
