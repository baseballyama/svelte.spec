<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('a')));
	console.log('had 1.0.0.0 1 ' + hasContext('c'));
	setContext('a', 7);
	$effect(() => {
		console.log('run 1.0.0.0 3');
		return () => console.log('teardown 1.0.0.0 3 ' + (document.getElementById('m1.0.0.0') !== null));
	});
</script>

<i id="m1.0.0.0"></i>
