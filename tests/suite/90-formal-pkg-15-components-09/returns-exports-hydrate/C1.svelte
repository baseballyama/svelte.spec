<svelte:options runes={true} />

<script>
	import { onDestroy } from 'svelte';

	let { at, p0: x0 } = $props();
	onDestroy(() => console.log(`${at}: teardown 1`));
	export function tell() {
		console.log(`${at}: x0 is ${x0}`);
	}
</script>

<b id={at}></b>
<i id="{at}.0"></i>
