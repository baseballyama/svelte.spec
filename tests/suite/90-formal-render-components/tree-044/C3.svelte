<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	console.log('got 0.0.0.0 0 ' + String(getContext('c')));
	$effect.pre(() => {
		console.log('init 0.0.0.0 1');
	});
	console.log('had 0.0.0.0 2 ' + hasContext('b'));
	onDestroy(() => console.log('teardown 0.0.0.0 3 ' + (document.getElementById('m0.0.0.0') !== null)));
</script>

<i id="m0.0.0.0"></i>
