<script>
	import { hasContext, onMount, setContext } from 'svelte';
	console.log('init 0.0.0.0.1 0');
	console.log('init 0.0.0.0.1 1');
	console.log('had 0.0.0.0.1 2 ' + hasContext('a'));
	setContext('b', 2);
	onMount(() => {
		console.log('run 0.0.0.0.1 4');
		return () => console.log('teardown 0.0.0.0.1 4 ' + (document.getElementById('m0.0.0.0.1') !== null));
	});
</script>

<i id="m0.0.0.0.1"></i>
