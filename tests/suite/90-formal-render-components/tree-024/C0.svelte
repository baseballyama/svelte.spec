<script>
	import { hasContext } from 'svelte';
	import C1 from './C1.svelte';
	import C6 from './C6.svelte';
	import C10 from './C10.svelte';
	$effect.pre(() => {
		console.log('init r 0');
	});
	console.log('had r 1 ' + hasContext('a'));
</script>

<i id="mr"></i>
<C1 />
<C6 />
<C10 />
