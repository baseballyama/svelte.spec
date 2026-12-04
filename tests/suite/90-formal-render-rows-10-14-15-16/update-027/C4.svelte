<script>
	import { getContext, hasContext } from 'svelte';
	console.log('had 0.0.0.0.1 0 ' + hasContext('b'));
	console.log('got 0.0.0.0.1 1 ' + String(getContext('a')));
</script>

<i id="m0.0.0.0.1"></i>
