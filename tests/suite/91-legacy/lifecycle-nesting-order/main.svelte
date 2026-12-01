<script>
	import { beforeUpdate, afterUpdate, onMount } from 'svelte';
	import Child from './Child.svelte';
	let v = 0;
	$: console.log('parent $:', v);
	beforeUpdate(() => console.log('parent before', v));
	afterUpdate(() => console.log('parent after', v));
	onMount(() => console.log('parent mount'));
</script>

<Child {v} />
<button on:click={() => v++}>x</button>
