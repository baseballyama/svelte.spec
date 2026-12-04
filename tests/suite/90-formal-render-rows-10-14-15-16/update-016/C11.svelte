<script>
	import { hasContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 2.1.0 0');
		return () => console.log('teardown 2.1.0 0 ' + (document.getElementById('m2.1.0') !== null));
	});
	console.log('had 2.1.0 1 ' + hasContext('a'));
	setContext('a', 9);
	setContext('a', 3);
	$effect(() => {
		console.log('run 2.1.0 4');
		return () => console.log('teardown 2.1.0 4 ' + (document.getElementById('m2.1.0') !== null));
	});
</script>

<i id="m2.1.0"></i>
