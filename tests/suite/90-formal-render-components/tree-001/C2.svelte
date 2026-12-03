<script>
	import { getContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.1 0');
		return () => console.log('teardown 0.1 0 ' + (document.getElementById('m0.1') !== null));
	});
	console.log('got 0.1 1 ' + String(getContext('c')));
	console.log('got 0.1 2 ' + String(getContext('c')));
	setContext('b', 2);
	setContext('a', 1);
</script>

<i id="m0.1"></i>
