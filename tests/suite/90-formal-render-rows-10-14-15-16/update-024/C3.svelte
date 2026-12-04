<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('had 0.1.0.0 0 ' + hasContext('b'));
	setContext('c', 1);
	setContext('c', 8);
	onMount(() => {
		console.log('run 0.1.0.0 3');
		return () => console.log('teardown 0.1.0.0 3 ' + (document.getElementById('m0.1.0.0') !== null));
	});
</script>

<i id="m0.1.0.0"></i>
