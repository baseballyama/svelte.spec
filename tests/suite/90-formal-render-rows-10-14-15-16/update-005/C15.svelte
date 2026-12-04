<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('got 1.0 0 ' + String(getContext('a')));
	console.log('had 1.0 1 ' + hasContext('c'));
	setContext('a', 5);
</script>

<i id="m1.0"></i>
