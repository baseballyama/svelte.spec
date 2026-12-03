<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	onDestroy(() => console.log('teardown 2.0.1 0 ' + (document.getElementById('m2.0.1') !== null)));
	onDestroy(() => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null)));
	$effect.pre(() => {
		console.log('init 2.0.1 2');
	});
	console.log('got 2.0.1 3 ' + String(getContext('a')));
	setContext('c', 7);
</script>

<i id="m2.0.1"></i>
