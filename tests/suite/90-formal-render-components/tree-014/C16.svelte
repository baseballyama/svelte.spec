<script>
	import { getContext, hasContext } from 'svelte';
	console.log('got 1.0.0.0 0 ' + String(getContext('a')));
	console.log('had 1.0.0.0 1 ' + hasContext('a'));
	console.log('got 1.0.0.0 2 ' + String(getContext('c')));
	console.log('init 1.0.0.0 3');
</script>

<i id="m1.0.0.0"></i>
