<script>
	import { getContext, setContext } from 'svelte';
	$effect.pre(() => {
		console.log('init 1.0.1.0.1 0');
	});
	console.log('got 1.0.1.0.1 1 ' + String(getContext('a')));
	setContext('a', 8);
</script>

<i id="m1.0.1.0.1"></i>
