<script>
	import Child from './Child.svelte';
</script>

<Child>
	{@const foo = 'bar'}
	{#snippet prop()}{foo}{/snippet}
</Child>
