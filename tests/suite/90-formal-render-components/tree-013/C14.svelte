<script>
	import { getContext, onMount } from 'svelte';
	console.log('got 2.1.0.0.0.1 0 ' + String(getContext('a')));
	onMount(() => {
		console.log('run 2.1.0.0.0.1 1');
	});
</script>

<i id="m2.1.0.0.0.1"></i>
