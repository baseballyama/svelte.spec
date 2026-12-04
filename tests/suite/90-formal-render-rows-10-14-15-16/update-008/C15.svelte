<script>
	import { getContext, onMount, setContext } from 'svelte';
	console.log('init 1.1.0 0');
	setContext('a', 6);
	$effect(() => {
		console.log('run 1.1.0 2');
		return () => console.log('teardown 1.1.0 2 ' + (document.getElementById('m1.1.0') !== null));
	});
	console.log('got 1.1.0 3 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 1.1.0 4');
		return () => console.log('teardown 1.1.0 4 ' + (document.getElementById('m1.1.0') !== null));
	});
</script>

<i id="m1.1.0"></i>
