<script>
	import { getContext, setContext } from 'svelte';
	setContext('b', 1);
	console.log('got 1 1 ' + String(getContext('a')));
</script>

<i id="m1"></i>
