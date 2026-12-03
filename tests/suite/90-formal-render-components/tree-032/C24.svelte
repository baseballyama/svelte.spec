<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import C25 from './C25.svelte';
	console.log('had 1.1.2 0 ' + hasContext('c'));
	console.log('got 1.1.2 1 ' + String(getContext('c')));
	setContext('c', 5);
	$effect.pre(() => {
		console.log('init 1.1.2 3');
	});
	$effect.pre(() => {
		console.log('init 1.1.2 4');
	});
</script>

<i id="m1.1.2"></i>
<C25 />
