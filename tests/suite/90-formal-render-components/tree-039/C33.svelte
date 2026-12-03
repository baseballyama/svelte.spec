<script>
	import { hasContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.0.1.1.0.1 0');
		return () => console.log('teardown 2.0.1.1.0.1 0 ' + (document.getElementById('m2.0.1.1.0.1') !== null));
	});
	console.log('had 2.0.1.1.0.1 1 ' + hasContext('b'));
	setContext('b', 4);
	console.log('init 2.0.1.1.0.1 3');
	$effect(() => {
		console.log('run 2.0.1.1.0.1 4');
		return () => console.log('teardown 2.0.1.1.0.1 4 ' + (document.getElementById('m2.0.1.1.0.1') !== null));
	});
</script>

<i id="m2.0.1.1.0.1"></i>
