<script>
	import { getContext, onMount, setContext } from 'svelte';
	setContext('b', 6);
	console.log('got 2.0.0.0 1 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2.0.0.0 2');
		return () => console.log('teardown 2.0.0.0 2 ' + (document.getElementById('m2.0.0.0') !== null));
	});
</script>

<i id="m2.0.0.0"></i>
