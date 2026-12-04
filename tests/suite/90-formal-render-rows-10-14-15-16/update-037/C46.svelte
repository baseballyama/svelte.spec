<script>
	import { hasContext } from 'svelte';
	import C47 from './C47.svelte';
	import C48 from './C48.svelte';
	console.log('init 2.2.0 0');
	console.log('had 2.2.0 1 ' + hasContext('b'));
	$effect.pre(() => {
		console.log('init 2.2.0 2');
	});
</script>

<i id="m2.2.0"></i>
<C47 />
<C48 />
