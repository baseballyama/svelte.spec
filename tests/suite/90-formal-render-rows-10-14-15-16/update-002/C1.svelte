<script>
	import { hasContext, setContext } from 'svelte';
	$effect(() => {
		console.log('run 0 0');
	});
	console.log('had 0 1 ' + hasContext('b'));
	setContext('b', 8);
	$effect(() => {
		console.log('run 0 3');
	});
</script>

<i id="m0"></i>
