<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 7);
	console.log('got 2.1.1.0.0 1 ' + String(getContext('b')));
	setContext('c', 6);
</script>

<i id="m2.1.1.0.0"></i>
