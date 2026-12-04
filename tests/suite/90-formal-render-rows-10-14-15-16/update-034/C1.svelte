<script>
	import { getContext, setContext } from 'svelte';
	setContext('c', 1);
	setContext('b', 3);
	console.log('got 0 2 ' + String(getContext('c')));
</script>

<i id="m0"></i>
