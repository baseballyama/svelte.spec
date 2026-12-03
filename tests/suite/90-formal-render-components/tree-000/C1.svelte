<script>
	import { getContext, setContext } from 'svelte';
	console.log('got 0 0 ' + String(getContext('c')));
	setContext('c', 7);
	setContext('a', 3);
</script>

<i id="m0"></i>
