<script>
	import Child from './Child.svelte';
</script>

<Child value={false} />
<Child value={NaN} />
<Child value={-0} />
<Child value={0n} />
<Child value={void 0} />
<Child {...{ value: undefined }} />
<Child {...{}} />
