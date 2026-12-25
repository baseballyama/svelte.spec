<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
<p>{#if f}<div>a</div>{/if}{#each [1] as x}<ul>{x}</ul>{/each}</p>
<form>{#key f}<form>b</form>{/key}</form>
