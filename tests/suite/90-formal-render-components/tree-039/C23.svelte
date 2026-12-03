<script>
	import { getContext, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 2.0.0.1.0.0 0');
	});
	setContext('c', 7);
	console.log('got 2.0.0.1.0.0 2 ' + String(getContext('a')));
	$effect(() => {
		console.log('run 2.0.0.1.0.0 3');
		return () => console.log('teardown 2.0.0.1.0.0 3 ' + (document.getElementById('m2.0.0.1.0.0') !== null));
	});
</script>

<i id="m2.0.0.1.0.0"></i>
