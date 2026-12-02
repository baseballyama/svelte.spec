<script>
	import Child from './Child.svelte';

	let testProps = $state({ color: 'red' });
</script>

<button onclick={() => (testProps = { color: 'blue' })}>color</button>
<button onclick={() => (testProps = { color: 'pink', options: 'baz' })}>options</button>

<Child {...testProps} />
<Child color={testProps.color} />
