<script>
	import { hasContext, setContext } from 'svelte';
	console.log('init 1.1.1.0.1 0');
	console.log('had 1.1.1.0.1 1 ' + hasContext('b'));
	setContext('c', 1);
	$effect(() => {
		console.log('run 1.1.1.0.1 3');
		return () => console.log('teardown 1.1.1.0.1 3 ' + (document.getElementById('m1.1.1.0.1') !== null));
	});
</script>

<i id="m1.1.1.0.1"></i>
