<script>
	import { getContext, onDestroy } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.1.0.0 0');
	});
	console.log('got 2.1.0.0 1 ' + String(getContext('c')));
	onDestroy(() => console.log('teardown 2.1.0.0 2 ' + (document.getElementById('m2.1.0.0') !== null)));
</script>

<i id="m2.1.0.0"></i>
