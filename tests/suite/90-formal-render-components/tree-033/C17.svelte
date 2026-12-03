<script>
	import { getContext, onDestroy, setContext } from 'svelte';
	console.log('got 2.0.2 0 ' + String(getContext('a')));
	setContext('a', 5);
	console.log('got 2.0.2 2 ' + String(getContext('b')));
	$effect.pre(() => {
		console.log('init 2.0.2 3');
	});
	onDestroy(() => console.log('teardown 2.0.2 4 ' + (document.getElementById('m2.0.2') !== null)));
</script>

<i id="m2.0.2"></i>
