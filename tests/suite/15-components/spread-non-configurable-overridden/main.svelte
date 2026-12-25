<script>
	import Child from './Child.svelte';

	const frozen = Object.freeze({ value: 'original' });
</script>

<Child {...frozen} value="attribute" />
<Child {...frozen} {...{ value: 'spread' }} />
