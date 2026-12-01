<script>
	import { onDestroy } from 'svelte';
	import Child from './Child.svelte';
	onDestroy(() => console.log('main destroy'));
	console.log('main script');
</script>

<Child name="outer">
	<Child name="inner-1" />
	<Child name="inner-2" />
</Child>
<Child name="sibling" />
