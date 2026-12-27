<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let o;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<p>{o.n}</p>
