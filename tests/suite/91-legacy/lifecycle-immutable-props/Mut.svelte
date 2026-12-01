<script>
	import { afterUpdate } from 'svelte';
	export let obj;
	afterUpdate(() => console.log('mut after', obj.n));
</script>
