<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 1.0.0.1.0 0 ' + String(getContext('a')));
	setContext('b', 4);
	$effect.pre(() => {
		console.log('init 1.0.0.1.0 2');
	});
</script>

<i id="m1.0.0.1.0"></i>
