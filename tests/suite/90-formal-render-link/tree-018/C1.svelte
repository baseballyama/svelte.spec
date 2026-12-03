<script>
	import { hasContext, setContext } from 'svelte';
	setContext('c', 3);
	console.log('had 0.0 1 ' + hasContext('a'));
	setContext('c', 2);
	setContext('b', 2);
	$effect(() => {
		console.log('run 0.0 4');
		return () => console.log('teardown 0.0 4 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
