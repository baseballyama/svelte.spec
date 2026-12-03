<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 2.0.1 0 ' + String(getContext('a')));
	setContext('c', 7);
	console.log('got 2.0.1 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.0.1 3');
		return () => console.log('teardown 2.0.1 3 ' + (document.getElementById('m2.0.1') !== null));
	});
</script>

<i id="m2.0.1"></i>
