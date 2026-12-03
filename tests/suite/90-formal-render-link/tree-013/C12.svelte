<script>
	import { getContext, hasContext, onMount, setContext } from 'svelte';
	setContext('a', 2);
	console.log('got 2.0.0.1 1 ' + String(getContext('a')));
	console.log('had 2.0.0.1 2 ' + hasContext('c'));
	onMount(() => {
		console.log('run 2.0.0.1 3');
		return () => console.log('teardown 2.0.0.1 3 ' + (document.getElementById('m2.0.0.1') !== null));
	});
</script>

<i id="m2.0.0.1"></i>
