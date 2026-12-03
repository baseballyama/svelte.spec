<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('init 2.0.0 0');
	$effect(() => {
		console.log('run 2.0.0 1');
	});
	console.log('got 2.0.0 2 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 2.0.0 3 ' + (document.getElementById('m2.0.0') !== null)));
	setContext('a', 1);
</script>

<i id="m2.0.0"></i>
