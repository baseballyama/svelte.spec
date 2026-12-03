<script>
	import { getContext, onMount, setContext } from 'svelte';
	console.log('got 1.0.0.0.0 0 ' + String(getContext('b')));
	setContext('a', 2);
	onMount(() => {
		console.log('run 1.0.0.0.0 2');
		return () => console.log('teardown 1.0.0.0.0 2 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0.0"></i>
