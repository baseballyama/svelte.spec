<script>
	import { hasContext, setContext } from 'svelte';
	setContext('c', 1);
	console.log('had 0.1.0.0.0 1 ' + hasContext('b'));
</script>

<i id="m0.1.0.0.0"></i>
