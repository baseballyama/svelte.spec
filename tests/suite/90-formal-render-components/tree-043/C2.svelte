<script>
	import { getContext, setContext } from 'svelte';
	setContext('b', 9);
	console.log('got 0.1 1 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 0.1 2');
	});
	$effect(() => {
		console.log('run 0.1 3');
		return () => console.log('teardown 0.1 3 ' + (document.getElementById('m0.1') !== null));
	});
</script>

<i id="m0.1"></i>
