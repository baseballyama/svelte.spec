<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 8);
	$effect(() => {
		console.log('run 0.0.1.0.1 1');
		return () => console.log('teardown 0.0.1.0.1 1 ' + (document.getElementById('m0.0.1.0.1') !== null));
	});
	console.log('got 0.0.1.0.1 2 ' + String(getContext('c')));
</script>

<i id="m0.0.1.0.1"></i>
