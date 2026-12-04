<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	onDestroy(() => console.log('teardown 0.2.1.1.0.0 0 ' + (document.getElementById('m0.2.1.1.0.0') !== null)));
	console.log('had 0.2.1.1.0.0 1 ' + hasContext('c'));
	$effect.pre(() => {
		console.log('init 0.2.1.1.0.0 2');
	});
	console.log('got 0.2.1.1.0.0 3 ' + String(getContext('b')));
</script>

<i id="m0.2.1.1.0.0"></i>
