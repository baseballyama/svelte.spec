<script>
	import { getContext } from 'svelte';
	console.log('got 0.1.2.1 0 ' + String(getContext('b')));
	console.log('init 0.1.2.1 1');
	$effect.pre(() => {
		console.log('init 0.1.2.1 2');
	});
</script>

<i id="m0.1.2.1"></i>
