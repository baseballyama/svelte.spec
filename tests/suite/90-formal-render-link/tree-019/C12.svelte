<script>
	import { getContext, setContext } from 'svelte';
	setContext('a', 4);
	console.log('got 1.2.0.0.0 1 ' + String(getContext('b')));
</script>

<i id="m1.2.0.0.0"></i>
