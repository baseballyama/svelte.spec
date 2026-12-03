<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0.0.1.0 0 ' + String(getContext('b')));
	setContext('a', 3);
	console.log('init 0.0.1.0 2');
	setContext('c', 1);
</script>

<i id="m0.0.1.0"></i>
