<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 2.0.1.0.0.1 0 ' + hasContext('b'));
	setContext('c', 7);
	onMount(() => {
		console.log('run 2.0.1.0.0.1 2');
		return () => console.log('teardown 2.0.1.0.0.1 2 ' + (document.getElementById('m2.0.1.0.0.1') !== null));
	});
	setContext('b', 7);
	onMount(() => {
		console.log('run 2.0.1.0.0.1 4');
	});
	onMount(() => {
		console.log('run 2.0.1.0.0.1 5');
		return () => console.log('teardown 2.0.1.0.0.1 5 ' + (document.getElementById('m2.0.1.0.0.1') !== null));
	});
</script>

<i id="m2.0.1.0.0.1"></i>
