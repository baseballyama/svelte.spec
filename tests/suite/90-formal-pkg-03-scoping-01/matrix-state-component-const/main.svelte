<script>
	import Child from './Child.svelte';
	let b = $state('state');
	const set = () => (b = 'other');
</script>

<button onclick={set}>set</button>
<Child title={b}>
	{@const b = 'inner'}
	<i>{b}</i>
</Child>
<i>{b}</i>
