<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let n;
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<button on:click={() => (n = 10)}>{n}</button>
