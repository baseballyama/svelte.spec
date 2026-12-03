<script>
	import { getContext, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.1.0.0 0');
	});
	setContext('b', 4);
	console.log('got 1.1.0.0 2 ' + String(getContext('b')));
	setContext('c', 3);
</script>

<i id="m1.1.0.0"></i>
