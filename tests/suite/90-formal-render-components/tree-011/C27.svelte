<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('b', 5);
	onMount(() => {
		console.log('run 2.0.1 1');
		return () => console.log('teardown 2.0.1 1 ' + (document.getElementById('m2.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1 2');
		return () => console.log('teardown 2.0.1 2 ' + (document.getElementById('m2.0.1') !== null));
	});
	onMount(() => {
		console.log('run 2.0.1 3');
	});
	console.log('had 2.0.1 4 ' + hasContext('b'));
</script>

<i id="m2.0.1"></i>
