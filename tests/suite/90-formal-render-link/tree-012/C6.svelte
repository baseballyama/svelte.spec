<script>
	import { onDestroy, setContext } from 'svelte';
	import C7 from './C7.svelte';
	setContext('a', 2);
	onDestroy(() => console.log('teardown 1.0 1 ' + (document.getElementById('m1.0') !== null)));
</script>

<i id="m1.0"></i>
<C7 />
