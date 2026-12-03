<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 2);
	console.log('got 1.1 1 ' + String(getContext('a')));
	console.log('init 1.1 2');
	$effect.pre(() => {
		console.log('init 1.1 3');
	});
</script>

<i id="m1.1"></i>
