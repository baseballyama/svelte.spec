<script>
	import Child from './Child.svelte';
	let e = '';
	let l = [];
</script>

<Child>{e}</Child><Child>{#if e}yes{/if}</Child><Child>{#each l as x}{x}{/each}</Child><Child><svelte:fragment slot="x">{e}</svelte:fragment></Child><button onclick={() => { e = 'now' }}>x</button><button onclick={() => { l = [1, 2] }}>x</button>
