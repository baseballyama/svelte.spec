<script>
	import Child from './Child.svelte';

	let props = $state({ propA: true, propB: undefined });
</script>

<button onclick={() => (props.propA = !props.propA)}>a</button>
<button onclick={() => (props.propB = props.propB ? undefined : 'defined')}>b</button>
<Child {...props} />
