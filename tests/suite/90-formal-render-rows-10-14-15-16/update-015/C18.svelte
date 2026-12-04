<script>
	import { hasContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 0.2.0.0 0');
		return () => console.log('teardown 0.2.0.0 0 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	console.log('had 0.2.0.0 1 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.2.0.0 2');
		return () => console.log('teardown 0.2.0.0 2 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	onMount(() => {
		console.log('run 0.2.0.0 3');
		return () => console.log('teardown 0.2.0.0 3 ' + (document.getElementById('m0.2.0.0') !== null));
	});
	setContext('c', 4);
</script>

<i id="m0.2.0.0"></i>
