<script>
	import { getContext, hasContext, onDestroy, setContext } from 'svelte';
	console.log('had 0.0.0.0.1 0 ' + hasContext('b'));
	setContext('b', 8);
	$effect.pre(() => {
		console.log('init 0.0.0.0.1 2');
	});
	console.log('got 0.0.0.0.1 3 ' + String(getContext('b')));
	console.log('init 0.0.0.0.1 4');
	onDestroy(() => console.log('teardown 0.0.0.0.1 5 ' + (document.getElementById('m0.0.0.0.1') !== null)));
</script>

<i id="m0.0.0.0.1"></i>
