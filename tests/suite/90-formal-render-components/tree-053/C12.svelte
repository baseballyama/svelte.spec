<script>
	import { getContext, onDestroy } from 'svelte';
	console.log('got 0.1.1.0 0 ' + String(getContext('a')));
	console.log('init 0.1.1.0 1');
	onDestroy(() => console.log('teardown 0.1.1.0 2 ' + (document.getElementById('m0.1.1.0') !== null)));
	$effect.pre(() => {
		console.log('init 0.1.1.0 3');
	});
</script>

<i id="m0.1.1.0"></i>
