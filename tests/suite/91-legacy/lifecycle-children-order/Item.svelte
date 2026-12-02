<script>
	import { afterUpdate, beforeUpdate, onMount } from 'svelte';
	export let index;
	export let n;
	function logRender(n) {
		console.log(index + ': render ' + n);
		return index;
	}
	beforeUpdate(() => console.log(index + ': beforeUpdate ' + n));
	afterUpdate(() => console.log(index + ': afterUpdate ' + n));
	onMount(() => console.log(index + ': onMount ' + n));
</script>

<li>{n}</li>
