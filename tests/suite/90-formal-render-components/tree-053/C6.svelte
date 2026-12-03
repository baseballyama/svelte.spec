<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.0.0.1.2 0 ' + String(getContext('a')));
	$effect.pre(() => {
		console.log('init 0.0.0.1.2 1');
	});
	setContext('b', 4);
	console.log('got 0.0.0.1.2 3 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 0.0.0.1.2 4');
		return () => console.log('teardown 0.0.0.1.2 4 ' + (document.getElementById('m0.0.0.1.2') !== null));
	});
</script>

<i id="m0.0.0.1.2"></i>
