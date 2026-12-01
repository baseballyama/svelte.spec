<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let value;
	beforeUpdate(() => console.log('before', value));
	afterUpdate(() => console.log('after', value));
</script>

<p>{value}</p>
