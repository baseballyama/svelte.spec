<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 0.0 0 ' + hasContext('a'));
	onMount(() => {
		console.log('run 0.0 1');
		return () => console.log('teardown 0.0 1 ' + (document.getElementById('m0.0') !== null));
	});
	setContext('a', 8);
	onMount(() => {
		console.log('run 0.0 3');
		return () => console.log('teardown 0.0 3 ' + (document.getElementById('m0.0') !== null));
	});
</script>

<i id="m0.0"></i>
