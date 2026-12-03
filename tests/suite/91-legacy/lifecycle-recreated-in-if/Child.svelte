<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	export let n;
	beforeUpdate(() => console.log('before ' + n));
	afterUpdate(() => console.log('after ' + n));
</script>

<p>{n}</p>
