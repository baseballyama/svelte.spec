<script>
	import { hasContext, onMount, setContext } from 'svelte';
	setContext('a', 3);
	console.log('init 2.1.1 1');
	console.log('had 2.1.1 2 ' + hasContext('c'));
	onMount(() => {
		console.log('run 2.1.1 3');
	});
	onMount(() => {
		console.log('run 2.1.1 4');
	});
</script>

<i id="m2.1.1"></i>
