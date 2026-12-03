<script>
	import { onDestroy, setContext } from 'svelte';
	import C1 from './C1.svelte';
	setContext('a', 1);
	onDestroy(() => console.log('teardown r 1 ' + (document.getElementById('mr') !== null)));
	$effect.pre(() => {
		console.log('init r 2');
	});
</script>

<i id="mr"></i>
<C1 />
