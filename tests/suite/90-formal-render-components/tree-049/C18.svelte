<script>
	import { hasContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 1.1.0.1.0.0 0');
		return () => console.log('teardown 1.1.0.1.0.0 0 ' + (document.getElementById('m1.1.0.1.0.0') !== null));
	});
	console.log('had 1.1.0.1.0.0 1 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 1.1.0.1.0.0 2');
	});
	setContext('c', 1);
	setContext('b', 4);
</script>

<i id="m1.1.0.1.0.0"></i>
