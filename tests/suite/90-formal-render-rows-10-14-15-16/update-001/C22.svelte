<script>
	import { getContext, hasContext } from 'svelte';
	console.log('init 2.0.1.0.1 0');
	console.log('init 2.0.1.0.1 1');
	console.log('had 2.0.1.0.1 2 ' + hasContext('c'));
	console.log('got 2.0.1.0.1 3 ' + String(getContext('b')));
</script>

<i id="m2.0.1.0.1"></i>
