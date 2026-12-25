<script>
	import Child from './Child.svelte';

	let upper = $state('OLD');
	let fixed = $state('fixed');
</script>

<Child bind:value={() => upper, (v) => (upper = v.toUpperCase())} />
<Child bind:value={() => fixed, () => {}} />
