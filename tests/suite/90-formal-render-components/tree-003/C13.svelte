<script>
	import { getContext, onMount, setContext } from 'svelte';
	console.log('got 0.0.1.1.0 0 ' + String(getContext('b')));
	setContext('a', 2);
	onMount(() => {
		console.log('run 0.0.1.1.0 2');
		return () => console.log('teardown 0.0.1.1.0 2 ' + (document.getElementById('m0.0.1.1.0') !== null));
	});
	console.log('init 0.0.1.1.0 3');
</script>

<i id="m0.0.1.1.0"></i>
