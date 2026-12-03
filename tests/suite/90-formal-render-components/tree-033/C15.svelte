<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 6);
	$effect.pre(() => {
		console.log('init 2.0.0 1');
	});
	console.log('got 2.0.0 2 ' + String(getContext('a')));
</script>

<i id="m2.0.0"></i>
