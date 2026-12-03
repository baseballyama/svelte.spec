<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('init 0.1.0.0 0');
	$effect.pre(() => {
		console.log('init 0.1.0.0 1');
	});
	console.log('got 0.1.0.0 2 ' + String(getContext('b')));
	onDestroy(() => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null)));
</script>

<i id="m0.1.0.0"></i>
