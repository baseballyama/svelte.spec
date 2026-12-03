<script>
	import { hasContext, setContext } from 'svelte';
	setContext('a', 6);
	console.log('had 0.0.0.0 1 ' + hasContext('a'));
</script>

<i id="m0.0.0.0"></i>
