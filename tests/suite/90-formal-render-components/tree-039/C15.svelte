<script>
	import { hasContext, onMount, setContext } from 'svelte';
	onMount(() => {
		console.log('run 1.0.0.0.0 0');
		return () => console.log('teardown 1.0.0.0.0 0 ' + (document.getElementById('m1.0.0.0.0') !== null));
	});
	setContext('a', 2);
	console.log('had 1.0.0.0.0 2 ' + hasContext('a'));
</script>

<i id="m1.0.0.0.0"></i>
