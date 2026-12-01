<script>
	import { onMount } from 'svelte';
	import Child from './Child.svelte';
	onMount(() => console.log('parent mount'));
</script>

<Child name="a" /><Child name="b" />
