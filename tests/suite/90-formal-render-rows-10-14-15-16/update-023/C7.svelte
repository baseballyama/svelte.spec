<script>
	import { getContext, hasContext, setContext } from 'svelte';
	console.log('had 1.0 0 ' + hasContext('c'));
	setContext('c', 3);
	console.log('got 1.0 2 ' + String(getContext('a')));
</script>

<i id="m1.0"></i>
