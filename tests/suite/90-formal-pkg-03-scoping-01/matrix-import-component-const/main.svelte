<script>
	import Child from './Child.svelte';
	import { b } from './dep.js';
</script>

<Child title={b}>
	{@const b = 'inner'}
	<i>{b}</i>
</Child>
<i>{b}</i>
