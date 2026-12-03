<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('b')));
	setContext('a', 7);
	console.log('init 1.0.0.0 2');
</script>

<i id="m1.0.0.0"></i>
