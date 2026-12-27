<script>
	import Child from './Child.svelte';
	let l = ['a', 'b'];
	let k = 'k';
</script>

{#each l as x}<Child>{x}{k}<b slot="s">{x}</b></Child>{/each}<button onclick={() => { l = ['c', 'd', 'e'] }}>x</button><button onclick={() => { k = 'K' }}>x</button>
