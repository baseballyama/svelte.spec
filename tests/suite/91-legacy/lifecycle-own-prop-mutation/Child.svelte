<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let o;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<button on:click={() => (o.n += 1)}>{o.n}</button>
